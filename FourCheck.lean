import FourData

/-!
# Integer verifier for the angular envelope

Its input is just a collection of nonnegative integers. The soundness of
the tests is proved separately. The exponents encode the bounds q^a,
where q = 127/128. An improvement has to save at least one exponent.
-/
namespace TasakaFour.Finite

def scale : Nat := 65536
def trig : Nat := 10000000
def unit : Nat := 1099511627776

def rel (a b : Nat) := (b+60-a)%60
def plus (a b : Nat) := (a+b)%60
def dist (j : Nat) := min j (60-j)
def arcDist (j m : Nat) :=
  let n := (2*m + (if j < 30 then 120 else 180) - j) % 120
  (n-60) + (60-n)

def field (row j : Nat) := (row >>> (16*j)) % 65536
def lower (j m : Nat) := field (lowerRow j) m
def upper (j m : Nat) := field (upperRow j) m

def entry (b c d : Nat) :=
  field (tableWord (b*6+c/10)) (c%10*60+d)
def rule (b c d : Nat) := entry b c d / 4096
def height (b c d : Nat) := entry b c d % 4096
def wt (a b c d : Nat) := height (rel a b) (rel a c) (rel a d)

def lo (a : Nat) := unit * 127^a / 128^a
def hi (a : Nat) := lo a + 1

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN f n + f n

def cap (j : Nat) (v : Nat → Nat) : Nat :=
  if j == 18 then min (v 38) (min (v 39) (v 40))
  else if j == 19 then min (v 39) (v 40)
  else if j == 20 then min (v 39) (min (v 40) (v 41))
  else if j == 40 then min (v 19) (min (v 20) (v 21))
  else if j == 41 then min (v 20) (v 21)
  else if j == 42 then min (v 20) (min (v 21) (v 22))
  else 0

def gain (j : Nat) (v : Nat → Nat) :=
  let e := cap j v
  scale*e + sumN (fun m => lower j m * (v m - e)) 60

def loss (j : Nat) (v : Nat → Nat) :=
  let e := cap j v
  if e == 0 then 0
  else sumN (fun m => upper j m * (e - v m)) 60

def hit (j : Nat) (v : Nat → Nat) :=
  radiusExponent j + (gain j v - loss j v)/scale

def w (a b c d : Nat) := hi (wt a b c d)
def divCost (a b c d : Nat) := w a c b d + w a d c b

def one (a b c d : Nat) :=
  hi (hit (rel a b) (fun m => wt a (plus a m) c d))
def pair (a b c d : Nat) := one a b c d + one b a c d

def across (a b c d : Nat) :=
  hi (hit (rel a c) (fun m => wt a b (plus a m) d)) +
  hi (hit (rel c a) (fun m => wt (plus c m) b c d))

def crossCost (a b c d : Nat) :=
  across a b c d + across b a d c +
  4*hi (radiusExponent (rel a c) + radiusExponent (rel b d))

def safe (i j : Nat) := decide (dist (rel i j) < 20)

def crossOK (a b c d target : Nat) : Bool :=
  safe a c && safe b d && decide (crossCost a b c d ≤ target)

def triOK (b c d target : Nat) : Bool :=
  ((b == 20 && c == 40) || (b == 40 && c == 20)) &&
  decide (pair 0 b c d ≤ target) &&
  decide (pair 0 c b d + w 0 d c b ≤ target) &&
  decide (pair b c 0 d + w b d c 0 ≤ target)

def zone (s i e : Nat) := (i == (s+e)%60) || (i == (s+e+1)%60)
def fitsAt (s a b c d : Nat) :=
  zone s a 0 && zone s b 0 && zone s c 20 && zone s d 40
def fits (a b c d : Nat) :=
  fitsAt a a b c d || fitsAt ((a+59)%60) a b c d
def leg (a b c d : Nat) :=
  fits a b c d || fits a c b d || fits a c d b || fits c d a b
def clustered (a b c d : Nat) :=
  leg a b c d || leg b a c d || leg a b d c || leg b a d c

def refOK (a b c d H : Nat) :=
  decide (rule (rel a b) (rel a c) (rel a d) < 8) && decide (H ≤ wt a b c d)

def check (b c d : Nat) : Bool :=
  let r := rule b c d
  let H := height b c d
  let t := lo (H+1)
  if r == 0 then decide (divCost 0 b c d ≤ t)
  else if r == 1 then decide (divCost b 0 c d ≤ t)
  else if r == 2 then clustered 0 b c d && decide (3*unit ≤ 5*t)
  else if r == 3 then safe 0 b && decide (pair 0 b c d ≤ t)
  else if r == 4 then crossOK 0 b c d t
  else if r == 5 then crossOK 0 b d c t
  else if r == 6 then triOK b c d t
  else if r == 7 then triOK b d c t
  else if r == 8 then refOK 0 b d c H
  else if r == 9 then refOK b 0 c d H
  else refOK b 0 d c H

def forallN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => forallN p n && p n

theorem forallN_spec {p : Nat → Bool} {n : Nat} (hp : forallN p n = true)
    {i : Nat} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [forallN,Bool.and_eq_true] at hp
    by_cases h : i = n
    · exact h.symm ▸ hp.2
    exact ih hp.1 (by omega)

def row (b c : Nat) := forallN (check b c) 60
def block (b : Nat) := forallN (row b) 60
def all := forallN block 60

end TasakaFour.Finite
