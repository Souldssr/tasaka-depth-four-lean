import FourLieCertificate

/-! Kernel-checked witness for weight 12. -/
namespace TasakaFour.Packed.N012
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (_i : ℕ) : Quad 0 :=
  ⟨0,0,0,0,rfl⟩

def dense (_a _b _c : ℕ) : ℕ :=
  0x0

def expand (x : ℕ) : ℕ :=

  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 30 31 33554431 0 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 12 :=
  certifiedLie 31 30 31 33554431 0 pick data valid

#print axioms TasakaFour.Packed.N012.iso
end TasakaFour.Packed.N012

/-! Kernel-checked witness for weight 14. -/
namespace TasakaFour.Packed.N014
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (_i : ℕ) : Quad 1 :=
  ⟨0,1,0,0,rfl⟩

def dense (a _b _c : ℕ) : ℕ :=
  if a < 1 then
    0x0
  else
    0x6

def expand (x : ℕ) : ℕ :=

  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 33 31 268435455 1 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 14 :=
  certifiedLie 31 33 31 268435455 1 pick data valid

#print axioms TasakaFour.Packed.N014.iso
end TasakaFour.Packed.N014

/-! Kernel-checked witness for weight 16. -/
namespace TasakaFour.Packed.N016
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 2 :=
  if i < 1 then
    ⟨0,1,0,1,rfl⟩
  else
    ⟨0,2,0,0,rfl⟩

def dense (a b _c : ℕ) : ℕ :=
  if a < 1 then
    0x0
  else
    if a < 2 then
      if b < 1 then
        0x0
      else
        0x31a
    else
      0x160

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 30)) &&& 0xf80000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 35 31 1073741823 2 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 16 :=
  certifiedLie 31 35 31 1073741823 2 pick data valid

#print axioms TasakaFour.Packed.N016.iso
end TasakaFour.Packed.N016

/-! Kernel-checked witness for weight 18. -/
namespace TasakaFour.Packed.N018
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 3 :=
  if i < 2 then
    if i < 1 then
      ⟨0,1,0,2,rfl⟩
    else
      ⟨0,1,1,1,rfl⟩
  else
    if i < 3 then
      ⟨0,1,2,0,rfl⟩
    else
      ⟨0,2,0,1,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 2 then
    0x0
  else
    if a < 3 then
      if b < 1 then
        if c < 1 then
          0xdecc4
        else
          0xddcc8
      else
        0x966c0
    else
      0xdb5d8

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 62)) &&& 0x3ff0000000000000003ff
  let x := (x ||| (x <<< 31)) &&& 0x1f00000001f00000001f00000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 36 31 2147483647 4 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 18 :=
  certifiedLie 31 36 31 2147483647 4 pick data valid

#print axioms TasakaFour.Packed.N018.iso
end TasakaFour.Packed.N018

/-! Kernel-checked witness for weight 20. -/
namespace TasakaFour.Packed.N020
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 4 :=
  if i < 3 then
    if i < 1 then
      ⟨0,1,0,3,rfl⟩
    else
      if i < 2 then
        ⟨0,1,1,2,rfl⟩
      else
        ⟨0,1,2,1,rfl⟩
  else
    if i < 4 then
      ⟨0,2,0,2,rfl⟩
    else
      if i < 5 then
        ⟨0,2,1,1,rfl⟩
      else
        ⟨0,4,0,0,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 3 then
    if a < 2 then
      0x0
    else
      if b < 1 then
        0x0
      else
        if b < 2 then
          if c < 1 then
            0x0
          else
            0x50c150f
        else
          0x2561d76b
  else
    if a < 4 then
      if b < 1 then
        if c < 1 then
          0x37e00721
        else
          0x22c248b3
      else
        0x9801aac
    else
      0x83062d1

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 128)) &&& 0xfffff00000000000000000000000000000000fffff
  let x := (x ||| (x <<< 64)) &&& 0x3ff0000000000000000ffc0000000000000003ff
  let x := (x ||| (x <<< 32)) &&& 0x3e00000001f00000000f800000007c00000003e00000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 37 31 4294967295 6 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 20 :=
  certifiedLie 31 37 31 4294967295 6 pick data valid

#print axioms TasakaFour.Packed.N020.iso
end TasakaFour.Packed.N020

/-! Kernel-checked witness for weight 22. -/
namespace TasakaFour.Packed.N022
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 5 :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        ⟨0,1,0,4,rfl⟩
      else
        ⟨0,1,1,3,rfl⟩
    else
      if i < 3 then
        ⟨0,1,2,2,rfl⟩
      else
        if i < 4 then
          ⟨0,1,3,1,rfl⟩
        else
          ⟨0,1,4,0,rfl⟩
  else
    if i < 7 then
      if i < 6 then
        ⟨0,2,0,3,rfl⟩
      else
        ⟨0,2,1,2,rfl⟩
    else
      if i < 8 then
        ⟨0,2,2,1,rfl⟩
      else
        if i < 9 then
          ⟨0,3,1,1,rfl⟩
        else
          ⟨0,4,0,1,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 4 then
    if a < 3 then
      0x0
    else
      if b < 1 then
        if c < 1 then
          0x39dd7503c9587
        else
          if c < 2 then
            0x2a51ac58d2479
          else
            0x39d53903c9587
      else
        if b < 2 then
          if c < 1 then
            0x2044da6d0f9c6
          else
            0x3b6bc7a7f0fa9
        else
          0x3ab989ad5a15d
  else
    if a < 5 then
      if b < 1 then
        if c < 1 then
          0x32f39a9569ba1
        else
          0x1f90c7a72db63
      else
        0x4fbf73b545de
    else
      0x82e05e72013e

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 264)) &&& 0xffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 132)) &&& 0xfffff000000000000000000000000000000000fffff000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 66)) &&& 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff00000000000000003ff
  let x := (x ||| (x <<< 33)) &&& 0x7c00000001f000000007c00000001f000000007c00000001f000000007c00000001f000000007c00000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 38 31 8589934591 10 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 22 :=
  certifiedLie 31 38 31 8589934591 10 pick data valid

#print axioms TasakaFour.Packed.N022.iso
end TasakaFour.Packed.N022

/-! Kernel-checked witness for weight 24. -/
namespace TasakaFour.Packed.N024
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 6 :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        ⟨0,1,0,5,rfl⟩
      else
        if i < 2 then
          ⟨0,1,1,4,rfl⟩
        else
          ⟨0,1,2,3,rfl⟩
    else
      if i < 5 then
        if i < 4 then
          ⟨0,1,3,2,rfl⟩
        else
          ⟨0,1,4,1,rfl⟩
      else
        if i < 6 then
          ⟨0,2,0,4,rfl⟩
        else
          ⟨0,2,1,3,rfl⟩
  else
    if i < 10 then
      if i < 8 then
        ⟨0,2,2,2,rfl⟩
      else
        if i < 9 then
          ⟨0,2,3,1,rfl⟩
        else
          ⟨0,2,4,0,rfl⟩
    else
      if i < 12 then
        if i < 11 then
          ⟨0,3,1,2,rfl⟩
        else
          ⟨0,4,0,2,rfl⟩
      else
        if i < 13 then
          ⟨0,4,1,1,rfl⟩
        else
          ⟨1,3,1,1,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 4 then
    if a < 3 then
      0x0
    else
      if b < 2 then
        if b < 1 then
          0x0
        else
          if c < 2 then
            0x0
          else
            0x37b31d281ece0b7585
      else
        if b < 3 then
          if c < 1 then
            0x220cf0be4aa6d8838d
          else
            0xc55a3751f78c6527
        else
          0x1914e627405560c122
  else
    if a < 5 then
      if b < 1 then
        if c < 1 then
          0x3ad586918b2a41c07b
        else
          if c < 2 then
            0x290a8de26a1c1bd930
          else
            0x1bc27452eed44ea290
      else
        if b < 2 then
          if c < 1 then
            0x6c72c31b23d16df26
          else
            0x5b1ba7bc19fb5af02
        else
          0x33ea8e50b29ca5c11a
    else
      if a < 6 then
        if b < 1 then
          if c < 1 then
            0x520f74bcf21e66acb
          else
            0x61f61d0f7b2af1eef
        else
          0x13078b08169f7aca8a
      else
        0x384670e92d421c0b19

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 264)) &&& 0xffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 132)) &&& 0xfffff000000000000000000000000000000000fffff000000000000000000000000000000000fffff000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 66)) &&& 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff00000000000000003ff00000000000000003ff00000000000000003ff
  let x := (x ||| (x <<< 33)) &&& 0x7c00000001f000000007c00000001f000000007c00000001f000000007c00000001f000000007c00000001f000000007c00000001f000000007c00000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 38 31 8589934591 14 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 24 :=
  certifiedLie 31 38 31 8589934591 14 pick data valid

#print axioms TasakaFour.Packed.N024.iso
end TasakaFour.Packed.N024

/-! Kernel-checked witness for weight 26. -/
namespace TasakaFour.Packed.N026
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 7 :=
  if i < 9 then
    if i < 4 then
      if i < 2 then
        if i < 1 then
          ⟨0,1,0,6,rfl⟩
        else
          ⟨0,1,1,5,rfl⟩
      else
        if i < 3 then
          ⟨0,1,2,4,rfl⟩
        else
          ⟨0,1,3,3,rfl⟩
    else
      if i < 6 then
        if i < 5 then
          ⟨0,1,4,2,rfl⟩
        else
          ⟨0,1,5,1,rfl⟩
      else
        if i < 7 then
          ⟨0,2,0,5,rfl⟩
        else
          if i < 8 then
            ⟨0,2,1,4,rfl⟩
          else
            ⟨0,2,2,3,rfl⟩
  else
    if i < 14 then
      if i < 11 then
        if i < 10 then
          ⟨0,2,3,2,rfl⟩
        else
          ⟨0,2,4,1,rfl⟩
      else
        if i < 12 then
          ⟨0,3,1,3,rfl⟩
        else
          if i < 13 then
            ⟨0,3,2,2,rfl⟩
          else
            ⟨0,3,3,1,rfl⟩
    else
      if i < 16 then
        if i < 15 then
          ⟨0,3,4,0,rfl⟩
        else
          ⟨0,4,0,3,rfl⟩
      else
        if i < 17 then
          ⟨0,4,1,2,rfl⟩
        else
          if i < 18 then
            ⟨0,5,1,1,rfl⟩
          else
            ⟨1,3,1,2,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 5 then
    if a < 4 then
      0x0
    else
      if b < 2 then
        if b < 1 then
          if c < 2 then
            if c < 1 then
              0x0
            else
              0x41c63252f3faa85813b652ae
          else
            if c < 3 then
              0x4413b3754329bc2681b939b7
            else
              0x691c6b90629d38d65c00a131
        else
          if c < 1 then
            0x49f1d96baa8654654bea2cd7
          else
            if c < 2 then
              0xaa3d43717bca70ecd1449bc
            else
              0x2a0b11c273ec5b257a50560a
      else
        if b < 3 then
          if c < 1 then
            0x7a06bd087045652b9bc7d9cc
          else
            0x5890416de6b87b90e8fa68ba
        else
          0x6641d19b3f32d3db4686a7d6
  else
    if a < 6 then
      if b < 1 then
        if c < 1 then
          0x2122d7449a38cebccb6b8e86
        else
          if c < 2 then
            0x667e3e64324ad93bb20a0f9
          else
            0x16b72d95d38e1414dc107a05
      else
        if b < 2 then
          if c < 1 then
            0x4942a5b48d1885883c1d4145
          else
            0x3fcaca6305a6cb8ecb3ed817
        else
          0x202d186ec6b4af34d59e0795
    else
      if a < 7 then
        if b < 1 then
          if c < 1 then
            0x19b54c8fda47334b8cb72f26
          else
            0x2487a668062992cc335c1001
        else
          0x54473ca578017dde510cd41d
      else
        0xca6119b1b31cb181bdcf838

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 544)) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff
  let x := (x ||| (x <<< 272)) &&& 0xffffffffff00000000000000000000000000000000000000000000000000000000000000000000ffffffffff00000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 136)) &&& 0xfffff0000000000000000000000000000000000fffff0000000000000000000000000000000000fffff0000000000000000000000000000000000fffff0000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 68)) &&& 0xffc00000000000000003ff00000000000000000ffc00000000000000003ff00000000000000000ffc00000000000000003ff00000000000000000ffc00000000000000003ff00000000000000000ffc00000000000000003ff
  let x := (x ||| (x <<< 34)) &&& 0x7c00000000f800000001f000000003e000000007c00000000f800000001f000000003e000000007c00000000f800000001f000000003e000000007c00000000f800000001f000000003e000000007c00000000f800000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 39 31 17179869183 19 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 26 :=
  certifiedLie 31 39 31 17179869183 19 pick data valid

#print axioms TasakaFour.Packed.N026.iso
end TasakaFour.Packed.N026

/-! Kernel-checked witness for weight 28. -/
namespace TasakaFour.Packed.N028
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 8 :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        if i < 1 then
          ⟨0,1,0,7,rfl⟩
        else
          if i < 2 then
            ⟨0,1,1,6,rfl⟩
          else
            ⟨0,1,2,5,rfl⟩
      else
        if i < 4 then
          ⟨0,1,3,4,rfl⟩
        else
          if i < 5 then
            ⟨0,1,4,3,rfl⟩
          else
            ⟨0,1,5,2,rfl⟩
    else
      if i < 9 then
        if i < 7 then
          ⟨0,1,6,1,rfl⟩
        else
          if i < 8 then
            ⟨0,2,0,6,rfl⟩
          else
            ⟨0,2,1,5,rfl⟩
      else
        if i < 10 then
          ⟨0,2,2,4,rfl⟩
        else
          if i < 11 then
            ⟨0,2,3,3,rfl⟩
          else
            ⟨0,2,4,2,rfl⟩
  else
    if i < 18 then
      if i < 15 then
        if i < 13 then
          ⟨0,2,5,1,rfl⟩
        else
          if i < 14 then
            ⟨0,3,1,4,rfl⟩
          else
            ⟨0,3,2,3,rfl⟩
      else
        if i < 16 then
          ⟨0,3,3,2,rfl⟩
        else
          if i < 17 then
            ⟨0,3,4,1,rfl⟩
          else
            ⟨0,4,0,4,rfl⟩
    else
      if i < 21 then
        if i < 19 then
          ⟨0,4,1,3,rfl⟩
        else
          if i < 20 then
            ⟨0,4,2,2,rfl⟩
          else
            ⟨0,4,3,1,rfl⟩
      else
        if i < 23 then
          if i < 22 then
            ⟨0,5,1,2,rfl⟩
          else
            ⟨0,6,1,1,rfl⟩
        else
          if i < 24 then
            ⟨1,3,1,3,rfl⟩
          else
            ⟨1,3,2,2,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 6 then
    if a < 4 then
      0x0
    else
      if a < 5 then
        if b < 3 then
          if b < 2 then
            0x0
          else
            if c < 1 then
              0x17d1712e19c4c872a3b894b2ebe9627e
            else
              if c < 2 then
                0x0
              else
                0x108270314d665067ea40f3a2050a470e
        else
          if b < 4 then
            if c < 1 then
              0x7d6188c56a9c2bbd8ea27b26a44e66d
            else
              0x5cd7ca03ae1bb9f14bad9ed167d40e6
          else
            0xddf1a751807d3bbc827739c18c9646e
      else
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x1a126d3b92be5c95d0252e6cbd5c8323
              else
                0xe3c5007650019f2c5d91731fd73c390
            else
              if c < 3 then
                0x1299b14ed2d691c2aa48ac8d3d81c34a
              else
                0x62088c575ac230e88f707a3fd070082
          else
            if c < 1 then
              0x7821c8a1864ee97e0f55e77c0622f2
            else
              if c < 2 then
                0x589c75d6ccb9b1af586586d5e24a89e
              else
                0x84809f6542a55a3239326eccd12cc9
        else
          if b < 3 then
            if c < 1 then
              0x14ed9ea0076340c35bcefe7dc482902f
            else
              0x852ae14c8b039d5c7e7114fa14d2c67
          else
            0x152ef4266406005a13a8d549c1aca04a
  else
    if a < 7 then
      if b < 1 then
        if c < 1 then
          0x157f268b622586207c84da23ed9f09e0
        else
          if c < 2 then
            0x1a43dcd9a3db25df7ef6216cbbc5c4a2
          else
            0xa065988f857908dc7308ef00ded0b1a
      else
        if b < 2 then
          if c < 1 then
            0x1792fc5344fda212fe9648ac3bd89fc2
          else
            0x100695d53650aaf572426522ed553b2e
        else
          0x190fa974b2cdab6cd9f0cd17bacf4ce5
    else
      if a < 8 then
        if b < 1 then
          if c < 1 then
            0x174bb1ad253c6fba6284eea99a8a2159
          else
            0x5c19a361318186f2a01781104a10282
        else
          0x1ad8f31e5d7cb20318762394486d8e51
      else
        0xd34537d89da695a8acb8d559824ae7a

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 544)) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff
  let x := (x ||| (x <<< 272)) &&& 0xffffffffff00000000000000000000000000000000000000000000000000000000000000000000ffffffffff00000000000000000000000000000000000000000000000000000000000000000000ffffffffff00000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 136)) &&& 0xfffff0000000000000000000000000000000000fffff0000000000000000000000000000000000fffff0000000000000000000000000000000000fffff0000000000000000000000000000000000fffff0000000000000000000000000000000000fffff0000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 68)) &&& 0x3ff00000000000000000ffc00000000000000003ff00000000000000000ffc00000000000000003ff00000000000000000ffc00000000000000003ff00000000000000000ffc00000000000000003ff00000000000000000ffc00000000000000003ff00000000000000000ffc00000000000000003ff
  let x := (x ||| (x <<< 34)) &&& 0x1f000000003e000000007c00000000f800000001f000000003e000000007c00000000f800000001f000000003e000000007c00000000f800000001f000000003e000000007c00000000f800000001f000000003e000000007c00000000f800000001f000000003e000000007c00000000f800000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 39 31 17179869183 25 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 28 :=
  certifiedLie 31 39 31 17179869183 25 pick data valid

#print axioms TasakaFour.Packed.N028.iso
end TasakaFour.Packed.N028
