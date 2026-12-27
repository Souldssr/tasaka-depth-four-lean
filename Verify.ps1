# Run an isolated verification against a pre-built mathlib checkout.
[CmdletBinding()]
param(
    [Parameter(Mandatory = $true)][string]$LeanBin,
    [Parameter(Mandatory = $true)][string]$Mathlib,
    [Parameter(Mandatory = $true)][string]$OutDir,
    [ValidateSet('FourAudit','FourIsoAudit')][string]$Module = 'FourAudit',
    [ValidateRange(1,128)][int]$Jobs = 3,
    [ValidateRange(1,128)][int]$WeightJobs = 1,
    [string]$Python = 'python.exe',
    [switch]$KernelReplay,
    # Nanoda is limited to the 17 FourAudit roots, even after a full build.
    [switch]$Nanoda,
    [ValidateRange(1,128)][int]$NanodaJobs = 1
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$binDir = (Resolve-Path -LiteralPath $LeanBin).Path
$mathDir = (Resolve-Path -LiteralPath $Mathlib).Path
$out = [IO.Path]::GetFullPath($ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutDir))
$prefix = $PSScriptRoot + [IO.Path]::DirectorySeparatorChar
if ($out -eq $PSScriptRoot -or $out.StartsWith($prefix, [StringComparison]::OrdinalIgnoreCase)) {
    throw 'Choose an output directory outside this repository.'
}
if (Test-Path -LiteralPath $out) { throw "A clean run needs a new directory. Already exists at $out" }
if ($WeightJobs -gt $Jobs) { throw 'WeightJobs must not exceed Jobs.' }
$pythonPath = (Get-Command $Python -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
$previousTemp = $env:TEMP
$previousTmp = $env:TMP
$previousEncoding = $env:PYTHONIOENCODING
$previousUtf8 = $env:PYTHONUTF8
function Invoke-TasakaPythonCheck {
    param([string[]]$Arguments)
    & $pythonPath -B -u @Arguments
    if ($LASTEXITCODE -ne 0) { throw "Check failed with exit code $LASTEXITCODE in $($Arguments[0])" }
}
Push-Location -LiteralPath $PSScriptRoot
try {
    $null = New-Item -ItemType Directory -Path $out -ErrorAction Stop
    $env:TEMP = $out
    $env:TMP = $out
    $env:PYTHONUTF8 = '1'
    $env:PYTHONIOENCODING = 'utf-8'
    $clean = Join-Path $out 'clean'
    $paths = @('--module', $Module, '--lean-bin', $binDir, '--mathlib', $mathDir)
    foreach ($test in @('review/files.py','review/test_audit.py','review/test_schedule.py','review/small.py','quickcheck.py','scripts/crown.py')) {
        Invoke-TasakaPythonCheck -Arguments @($test)
    }
    Invoke-TasakaPythonCheck -Arguments (@('verify.py') + $paths + @('--out', $clean, '--jobs', "$Jobs", '--weight-jobs', "$WeightJobs"))
    $audit = @('review/recheck.py') + $paths + @('--build-run', $clean)
    Invoke-TasakaPythonCheck -Arguments $audit
    if ($KernelReplay) {
        Invoke-TasakaPythonCheck -Arguments ($audit + @('--kernel'))
    }
    if ($Nanoda) {
        $obj = Join-Path $clean 'build'
        $exp = Join-Path $out 'export'
        Write-Output 'Nanoda checks the 17 FourAudit declarations and their dependencies.'
        Invoke-TasakaPythonCheck -Arguments @('check_export.py', '--module', 'FourAudit',
            '--lean-bin', $binDir, '--mathlib', $mathDir, '--build', $obj,
            '--out', $exp, '--jobs', "$NanodaJobs")
    }
    Write-Output "Completed checks for $Module in $out"
} finally {
    $env:TEMP = $previousTemp
    $env:TMP = $previousTmp
    $env:PYTHONIOENCODING = $previousEncoding
    $env:PYTHONUTF8 = $previousUtf8
    Pop-Location
}
