import FourLieCertificate

/-! Kernel-checked witness for weight 32. -/
namespace TasakaFour.Packed.N032
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 10 :=
  if i < 20 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            ⟨0,1,0,9,rfl⟩
          else
            ⟨0,1,1,8,rfl⟩
        else
          if i < 3 then
            ⟨0,1,2,7,rfl⟩
          else
            if i < 4 then
              ⟨0,1,3,6,rfl⟩
            else
              ⟨0,1,4,5,rfl⟩
      else
        if i < 7 then
          if i < 6 then
            ⟨0,1,5,4,rfl⟩
          else
            ⟨0,1,6,3,rfl⟩
        else
          if i < 8 then
            ⟨0,1,7,2,rfl⟩
          else
            if i < 9 then
              ⟨0,2,0,8,rfl⟩
            else
              ⟨0,2,1,7,rfl⟩
    else
      if i < 15 then
        if i < 12 then
          if i < 11 then
            ⟨0,2,2,6,rfl⟩
          else
            ⟨0,2,3,5,rfl⟩
        else
          if i < 13 then
            ⟨0,2,4,4,rfl⟩
          else
            if i < 14 then
              ⟨0,2,5,3,rfl⟩
            else
              ⟨0,2,6,2,rfl⟩
      else
        if i < 17 then
          if i < 16 then
            ⟨0,2,7,1,rfl⟩
          else
            ⟨0,3,1,6,rfl⟩
        else
          if i < 18 then
            ⟨0,3,2,5,rfl⟩
          else
            if i < 19 then
              ⟨0,3,3,4,rfl⟩
            else
              ⟨0,3,4,3,rfl⟩
  else
    if i < 30 then
      if i < 25 then
        if i < 22 then
          if i < 21 then
            ⟨0,3,5,2,rfl⟩
          else
            ⟨0,3,6,1,rfl⟩
        else
          if i < 23 then
            ⟨0,4,0,6,rfl⟩
          else
            if i < 24 then
              ⟨0,4,1,5,rfl⟩
            else
              ⟨0,4,2,4,rfl⟩
      else
        if i < 27 then
          if i < 26 then
            ⟨0,4,3,3,rfl⟩
          else
            ⟨0,4,4,2,rfl⟩
        else
          if i < 28 then
            ⟨0,4,5,1,rfl⟩
          else
            if i < 29 then
              ⟨0,5,1,4,rfl⟩
            else
              ⟨0,5,2,3,rfl⟩
    else
      if i < 35 then
        if i < 32 then
          if i < 31 then
            ⟨0,5,3,2,rfl⟩
          else
            ⟨0,6,1,3,rfl⟩
        else
          if i < 33 then
            ⟨0,6,2,2,rfl⟩
          else
            if i < 34 then
              ⟨0,6,3,1,rfl⟩
            else
              ⟨0,7,1,2,rfl⟩
      else
        if i < 38 then
          if i < 36 then
            ⟨1,3,1,5,rfl⟩
          else
            if i < 37 then
              ⟨1,3,2,4,rfl⟩
            else
              ⟨1,3,3,3,rfl⟩
        else
          if i < 39 then
            ⟨1,3,4,2,rfl⟩
          else
            if i < 40 then
              ⟨1,4,2,3,rfl⟩
            else
              ⟨1,5,2,2,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 7 then
    if a < 5 then
      0x0
    else
      if a < 6 then
        if b < 4 then
          if b < 3 then
            0x0
          else
            if c < 1 then
              0x190cf5d9d5f62ae3564ee58f7ac2e97e524137655e78d32da67c
            else
              if c < 2 then
                0x3677c344cb0182698dcdcdedea728d80f5e4d2890f1e7680708
              else
                0x1780d5d152f30bb1a191fe7319064dded71811cf0bf6dd144a85
        else
          if b < 5 then
            if c < 1 then
              0x16316cd646b550cb949108257daf549a8ea165bfa8315c2289a9
            else
              0x7e737c25770352d3e12011a52175f30cac98bbf5344ee94f47e
          else
            0x9ccfc5beedebee802ddd9960f59033c2cc347606b59793136d9
      else
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x1c19bdc374d5b50f5a86f57d2352bfcac1798deed12ea2f93d4e
              else
                0x11b2df029d6818e1bcefb3293165ea493ad2b1393a758a21a178
            else
              if c < 3 then
                0xa7b971494ccd91ad781934f4acaf94c22c82a438ab3b7b80ee9
              else
                if c < 4 then
                  0x1024cc04ac17c152ce41d0f2600aa447a60c0efb38d0dcdc8a73
                else
                  0x18c1f3ab3b136f157f1b36ca61a7278276a0b5f709b32dc6d979
          else
            if c < 2 then
              if c < 1 then
                0x1290b678eb481a5fa56dac020b7003c70a3861f8c8c852ad51d6
              else
                0xe28e6c808d7a416aae0a63c6a85154a32e16b8cf869293b3bcf
            else
              if c < 3 then
                0x2b95ec12e505c652adf06a815ec5c5b6bd206393d2a8b482df6
              else
                0x30d619d43983091714b614fa41083280342c62095811b4ec4b4
        else
          if b < 3 then
            if c < 1 then
              0x1e5daa17e5a5788ac8af84815804e024349c9f7b2ce5ab72a556
            else
              if c < 2 then
                0x131d036e62d4be90a01a0ba80ba6eef28b5fd6ce825844c8861a
              else
                0x15d8396b1747f382ac6d8dcc34b6a6235362d8a195ad508d1cdd
          else
            if b < 4 then
              if c < 1 then
                0x18e8f29ec7c0571fe0f4cf37bb7ea3989a8fec50317b418a6237
              else
                0x1178d99a6d6c181c1363dd51f535f51233632888e6649421f877
            else
              0x111a199f11e5f74950eb4b2c930ec9f3660e7dddd0204729ed2f
  else
    if a < 9 then
      if a < 8 then
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x1d66c29df62bf0589701433d25953336408db7327e78d0de0bc8
              else
                0x7a456442c0fdc26cc916a93fde05923b534448ac4e4638ae6aa
            else
              if c < 3 then
                0x16598b558a08a77a7623927b5503e76f1e170a63cf3a54f0a0e5
              else
                0x1d7d81e5a3c37037cce445281409a65a3ce692e05e72aac033a0
          else
            if c < 1 then
              0x19d14059f29446c70cfa0d416eb062aa62f5129e6919c0a3991c
            else
              if c < 2 then
                0x177bdece1de2a36c34aa2be02a9806d6547c85948999d69bd295
              else
                0x113433a15e3629a7d1d84bcafccd45cf8f096f51dac948f23500
        else
          if b < 3 then
            if c < 1 then
              0x7f23442ca473e99a88f7c7ba6139235cf7c10093be574052a74
            else
              0x104a5cd556fbac4a25af3b8815a5411dbb4f99d28c1b17a0a94f
          else
            0x1078c72af156535b5d323bc98bea5195db0da5a771d6244f4741
      else
        if b < 1 then
          if c < 1 then
            0xab446f93da5d4aab48957ca9eaf4f862d0b1624bd3bb28d0990
          else
            if c < 2 then
              0x1801d6d8ca6b5ebad0e1a176b336b43185a2dee145b1efc1baa5
            else
              0x272859c8c6c1b13976486dab60d68b85084d11ad17f080cc9cf
        else
          if b < 2 then
            if c < 1 then
              0x700dbe62fc78be67ab2c298277c0c0a8c0d95be7d021f26bc28
            else
              0x1e9e6ce75b1de5dc5a4bd7590312cdf17e69d4db1c1078ac2ac8
          else
            0x1a95b502a6345ec13e03978dbe0f1574e5f2696cf9fa905ddf7
    else
      if a < 10 then
        if b < 1 then
          if c < 1 then
            0x126c5a9f32fd42e26a97a491aaa1e23dc61675d33a304088a713
          else
            0xca475cac89acfb2cb10d623ce12a9a05c19828d21c9af400f77
        else
          0x154b863c0cf8705f51cb8142f8992a3007498dd17859b588bc7e
      else
        0xc73d5ed54fd41576ad71b376e5aed3bd1d636d79943cecc11c3

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 1120)) &&& 0xffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 560)) &&& 0xffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff
  let x := (x ||| (x <<< 280)) &&& 0xffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 140)) &&& 0xfffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff00000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 70)) &&& 0x3ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff000000000000000003ff
  let x := (x ||| (x <<< 35)) &&& 0x1f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f000000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 40 31 34359738367 41 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 32 :=
  certifiedLie 31 40 31 34359738367 41 pick data valid

#print axioms TasakaFour.Packed.N032.iso
end TasakaFour.Packed.N032
