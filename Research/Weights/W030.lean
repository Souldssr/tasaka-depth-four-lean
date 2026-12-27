import FourLieCertificate

/-! Kernel-checked witness for weight 30. -/
namespace TasakaFour.Packed.N030
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 9 :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            ⟨0,1,0,8,rfl⟩
          else
            ⟨0,1,1,7,rfl⟩
        else
          if i < 3 then
            ⟨0,1,2,6,rfl⟩
          else
            ⟨0,1,3,5,rfl⟩
      else
        if i < 6 then
          if i < 5 then
            ⟨0,1,4,4,rfl⟩
          else
            ⟨0,1,5,3,rfl⟩
        else
          if i < 7 then
            ⟨0,1,6,2,rfl⟩
          else
            ⟨0,1,7,1,rfl⟩
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            ⟨0,2,0,7,rfl⟩
          else
            ⟨0,2,1,6,rfl⟩
        else
          if i < 11 then
            ⟨0,2,2,5,rfl⟩
          else
            ⟨0,2,3,4,rfl⟩
      else
        if i < 14 then
          if i < 13 then
            ⟨0,2,4,3,rfl⟩
          else
            ⟨0,2,5,2,rfl⟩
        else
          if i < 15 then
            ⟨0,2,6,1,rfl⟩
          else
            ⟨0,3,1,5,rfl⟩
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            ⟨0,3,2,4,rfl⟩
          else
            ⟨0,3,3,3,rfl⟩
        else
          if i < 19 then
            ⟨0,3,4,2,rfl⟩
          else
            ⟨0,3,5,1,rfl⟩
      else
        if i < 22 then
          if i < 21 then
            ⟨0,4,0,5,rfl⟩
          else
            ⟨0,4,1,4,rfl⟩
        else
          if i < 23 then
            ⟨0,4,2,3,rfl⟩
          else
            ⟨0,4,3,2,rfl⟩
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            ⟨0,4,4,1,rfl⟩
          else
            ⟨0,5,1,3,rfl⟩
        else
          if i < 27 then
            ⟨0,5,2,2,rfl⟩
          else
            ⟨0,5,3,1,rfl⟩
      else
        if i < 30 then
          if i < 29 then
            ⟨0,6,1,2,rfl⟩
          else
            ⟨1,3,1,4,rfl⟩
        else
          if i < 31 then
            ⟨1,3,2,3,rfl⟩
          else
            if i < 32 then
              ⟨1,3,3,2,rfl⟩
            else
              ⟨1,4,2,2,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 7 then
    if a < 5 then
      0x0
    else
      if a < 6 then
        if b < 2 then
          if b < 1 then
            if c < 3 then
              if c < 2 then
                0x0
              else
                0x16a446d9231d6be12ad5080206feedec820bedebd0
            else
              if c < 4 then
                0xd304caaf48015654b04c2c7277cd1a9c970813e38
              else
                0x15c1309b5e11f0312d13081cdde3caa53d061474c3
          else
            if c < 2 then
              if c < 1 then
                0x4271290b25346563d256fc38e4a527b2c3024eabc
              else
                0x18a5197515fa17b25c9650623a10a3c865c5b126c5
            else
              if c < 3 then
                0x929debb14492ec3ac479a52ea6b30bd12661b635c
              else
                0x18951e372fb218a4a7e9bc38138f46e5b336e11683
        else
          if b < 3 then
            if c < 1 then
              0x18a485403c03630499e3c4bb4a93c3487b544d1781
            else
              if c < 2 then
                0x1ef74d3ba95e99d1d58877ce44283d677bf7a747d7
              else
                0x1a7b8659bd367ef07c2f7899b2f9903eca06584f19
          else
            if b < 4 then
              if c < 1 then
                0x6e114338eb9e56ee8273f347149b1b8017e4c93c
              else
                0x11ae254d95d198a5eee211e84a8596e7ded54b6e22
            else
              0x1da5286cc132ea6d141e60f10d4d76531eca498284
      else
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x13cd6ea01202e70d6a1f427763e4b4c8e799df7122
              else
                0x31a0af3485346313becd65f2f94e68003861504f7
            else
              if c < 3 then
                0x14d2193a1ebe717d3a62b3c1f7914016e7784d74a1
              else
                0x18d87bb384e764c9f0f8c1e2e95c70679065660c8
          else
            if c < 1 then
              0x1daadb28dd3236a270087874a2541a4e797c605ad9
            else
              if c < 2 then
                0x1a7ef2d6027c641705a5dd55f8b2d14c2f6c37e10c
              else
                0x594b32326d89130d0b149bc89e8c898154798de7a
        else
          if b < 3 then
            if c < 1 then
              0x1bf4e11da76f27b8696bce862af9d28cf31b620c22
            else
              0xf43a792ee771d300c209ca83b8bf68bc124c6eae5
          else
            0x155b6321bdf38cd6d4dde7eab28486604fa6d2829c
  else
    if a < 8 then
      if b < 1 then
        if c < 1 then
          0xa6f4c9c46bc533bb04f561b7464eaad313a6b673a
        else
          if c < 2 then
            0x1996a4fcb4aea80966b68a3aa6a0b4e88d74de6c0d
          else
            0x17e348e400bae772190e9482311a43c6d023cea671
      else
        if b < 2 then
          if c < 1 then
            0x506e02c2c6a42496696293159609cdd4c26f54780
          else
            0x12721c736a672e6962ac7c2f4ac2db13dfa62a1cac
        else
          0x213f7af297dac5961012d050007bae3402676f914
    else
      if a < 9 then
        if b < 1 then
          if c < 1 then
            0x1c380e216c744b0c2ecc868c403092ebcfb1812f5
          else
            0x70028dd55f1c69925a9a9cb6f5db4234d862b1dad
        else
          0x15f114e785be9f1aef79a7eb4dee5f776834975b89
      else
        0xf616fb4a0362729bebc3d40ea3ba4cf8f5e15d9a3

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 1120)) &&& 0xffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 560)) &&& 0xffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff
  let x := (x ||| (x <<< 280)) &&& 0xffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 140)) &&& 0xfffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 70)) &&& 0x3ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff
  let x := (x ||| (x <<< 35)) &&& 0x1f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 40 31 34359738367 33 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 30 :=
  certifiedLie 31 40 31 34359738367 33 pick data valid

#print axioms TasakaFour.Packed.N030.iso
end TasakaFour.Packed.N030
