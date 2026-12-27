import FourLieCertificate

/-! Kernel-checked witness for weight 36. -/
namespace TasakaFour.Packed.N036
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 12 :=
  if i < 31 then
    if i < 15 then
      if i < 7 then
        if i < 3 then
          if i < 1 then
            ⟨0,1,0,11,rfl⟩
          else
            if i < 2 then
              ⟨0,1,1,10,rfl⟩
            else
              ⟨0,1,2,9,rfl⟩
        else
          if i < 5 then
            if i < 4 then
              ⟨0,1,3,8,rfl⟩
            else
              ⟨0,1,4,7,rfl⟩
          else
            if i < 6 then
              ⟨0,1,5,6,rfl⟩
            else
              ⟨0,1,6,5,rfl⟩
      else
        if i < 11 then
          if i < 9 then
            if i < 8 then
              ⟨0,1,7,4,rfl⟩
            else
              ⟨0,1,8,3,rfl⟩
          else
            if i < 10 then
              ⟨0,1,9,2,rfl⟩
            else
              ⟨0,2,0,10,rfl⟩
        else
          if i < 13 then
            if i < 12 then
              ⟨0,2,1,9,rfl⟩
            else
              ⟨0,2,2,8,rfl⟩
          else
            if i < 14 then
              ⟨0,2,3,7,rfl⟩
            else
              ⟨0,2,4,6,rfl⟩
    else
      if i < 23 then
        if i < 19 then
          if i < 17 then
            if i < 16 then
              ⟨0,2,5,5,rfl⟩
            else
              ⟨0,2,6,4,rfl⟩
          else
            if i < 18 then
              ⟨0,2,7,3,rfl⟩
            else
              ⟨0,2,8,2,rfl⟩
        else
          if i < 21 then
            if i < 20 then
              ⟨0,2,9,1,rfl⟩
            else
              ⟨0,3,1,8,rfl⟩
          else
            if i < 22 then
              ⟨0,3,2,7,rfl⟩
            else
              ⟨0,3,3,6,rfl⟩
      else
        if i < 27 then
          if i < 25 then
            if i < 24 then
              ⟨0,3,4,5,rfl⟩
            else
              ⟨0,3,5,4,rfl⟩
          else
            if i < 26 then
              ⟨0,3,6,3,rfl⟩
            else
              ⟨0,3,7,2,rfl⟩
        else
          if i < 29 then
            if i < 28 then
              ⟨0,4,0,8,rfl⟩
            else
              ⟨0,4,1,7,rfl⟩
          else
            if i < 30 then
              ⟨0,4,2,6,rfl⟩
            else
              ⟨0,4,3,5,rfl⟩
  else
    if i < 47 then
      if i < 39 then
        if i < 35 then
          if i < 33 then
            if i < 32 then
              ⟨0,4,4,4,rfl⟩
            else
              ⟨0,4,5,3,rfl⟩
          else
            if i < 34 then
              ⟨0,4,6,2,rfl⟩
            else
              ⟨0,4,7,1,rfl⟩
        else
          if i < 37 then
            if i < 36 then
              ⟨0,5,1,6,rfl⟩
            else
              ⟨0,5,2,5,rfl⟩
          else
            if i < 38 then
              ⟨0,5,3,4,rfl⟩
            else
              ⟨0,5,4,3,rfl⟩
      else
        if i < 43 then
          if i < 41 then
            if i < 40 then
              ⟨0,5,5,2,rfl⟩
            else
              ⟨0,5,6,1,rfl⟩
          else
            if i < 42 then
              ⟨0,6,1,5,rfl⟩
            else
              ⟨0,6,2,4,rfl⟩
        else
          if i < 45 then
            if i < 44 then
              ⟨0,6,3,3,rfl⟩
            else
              ⟨0,6,4,2,rfl⟩
          else
            if i < 46 then
              ⟨0,7,1,4,rfl⟩
            else
              ⟨0,7,2,3,rfl⟩
    else
      if i < 55 then
        if i < 51 then
          if i < 49 then
            if i < 48 then
              ⟨0,7,3,2,rfl⟩
            else
              ⟨0,8,2,2,rfl⟩
          else
            if i < 50 then
              ⟨0,8,3,1,rfl⟩
            else
              ⟨1,3,1,7,rfl⟩
        else
          if i < 53 then
            if i < 52 then
              ⟨1,3,2,6,rfl⟩
            else
              ⟨1,3,3,5,rfl⟩
          else
            if i < 54 then
              ⟨1,3,4,4,rfl⟩
            else
              ⟨1,3,5,3,rfl⟩
      else
        if i < 59 then
          if i < 57 then
            if i < 56 then
              ⟨1,3,6,2,rfl⟩
            else
              ⟨1,4,2,5,rfl⟩
          else
            if i < 58 then
              ⟨1,4,3,4,rfl⟩
            else
              ⟨1,4,4,3,rfl⟩
        else
          if i < 61 then
            if i < 60 then
              ⟨1,4,5,2,rfl⟩
            else
              ⟨1,5,2,4,rfl⟩
          else
            if i < 62 then
              ⟨1,5,3,3,rfl⟩
            else
              ⟨1,6,2,3,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 9 then
    if a < 7 then
      if a < 6 then
        0x0
      else
        if b < 4 then
          if b < 3 then
            0x0
          else
            if c < 3 then
              0x0
            else
              0x3744d54b2e4fcb28c853a233f04394313ae9bd2b1d42885f8ef811b93806af08ccb216dce623bb4
        else
          if b < 5 then
            if c < 1 then
              0x248b3f41951230d92511873aea09b72dcfc320e77131aa649ea1998ac0e51e11800619f472e38e4
            else
              if c < 2 then
                0xc66e2619328fe79d52994d08b53cc862aec52ba750d42805c504767970f618dd804a04d167cead
              else
                0x67972bdfc749ea540cd02191a29f339a6df72db0b845ef828680a9b19d1aa0d45b9999200dba735
          else
            if b < 6 then
              if c < 1 then
                0x70628bd959ebaa88d6c970fabb21a3f55053b8dca2bdcc2f17d558702dc9e7b20f4a39f286885e0
              else
                0x622e3b108f600c9f6fbc0ce4f4ceb80d4dca7b2423d27a0729f6743e502620373d5fbf055bc700c
            else
              0x6e136926359915b840c153866316b60e3d8c40d02c0531554b58edd13b6ad31b19012dbb5e189d6
    else
      if a < 8 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0x509050da0d9906677981349cc8c4ae876b6d5a8361e5517afbb0ca3f92788f188c588430528aad2
              else
                if c < 2 then
                  0x6c70ba50f3e72989dc6dadb7e00dcf3f6991eee5a62848f66b906a96d9d36c022585823df49ad70
                else
                  0x5f1579b7c7a19c224ef976042067b814e63f606f767d1d9f0819535e210637bc6c57ae8378c5938
            else
              if c < 4 then
                0x2d75ba5594a3c56b57540169f464cb22172f96c35f6bd2a76aca7dd4ed6afaef884eee6c6bde068
              else
                if c < 5 then
                  0x708f5970635e91eb06e7db8e0bfcc0f552e32c3728fc29592190ccaaf198e0c9af3908ee87e4016
                else
                  0x31e4c582b2b52c834c68b80b68fd80018e1006a16addaa6aee875e369004c30ead790e3ed030496
          else
            if b < 2 then
              if c < 2 then
                if c < 1 then
                  0x5d33122009485a24b84f40bf1e4518c53a9b7be2ebc42ef94bc06174e713834e4df34b4a55c287
                else
                  0x14884032c98b67e233c944e43e15255e7def6c12d708e04c685c0117352b07061010484da5ec52e
              else
                if c < 3 then
                  0x6b2dc817c07617239512ed4186c07d629700b4083a887f2f60bb868faf0d52a750da7645968191c
                else
                  if c < 4 then
                    0x4ae56c381cd9973e930a34a3c3d084ec8309d094fdeb72711aabee6b4c995b7241e040b0ad6365
                  else
                    0x6d07b3160776b31a1d55b207ae6e9111ad99c4b514e1b618eadd9bc375347bce3e98c3e89c2c65
            else
              if c < 2 then
                if c < 1 then
                  0x3c92a8d5b6ec03ef4ab119d1b02ebbcc193f48b79e3b21e239bd2ee62878c4844be3e7dd0c92c66
                else
                  0x7456b13a8db59298fd7f5c12f60c0e1fcf735a69a56fc0ef96f9fe9a0003508aeaf1676a7689615
              else
                if c < 3 then
                  0x2c44729c88a4ac9066cf6675caca79c37a8e8dbe8eeb14decad527e08fd608c71376773d4bac6c7
                else
                  0x6468506051904e241b9f678f888689048d3b93346430934f4be98b0e2c4f3f8bd5049c2659e3c8e
        else
          if b < 4 then
            if c < 1 then
              0x7b2d08f02792b8461e41dda480856719050ab22addc42733e08931972013e81a59b67859e97239b
            else
              if c < 2 then
                0xa8ee3615c155410b8817a08e766ae5d38999c8446fa696525c1f0bafb8342c8de9332e5ec56739
              else
                0x11a5a6e6f8d4b2a487954671ecbc7aaf95a8877453ada50f0c4f2ea7b483c2a64f32d828d23ef84
          else
            if b < 5 then
              if c < 1 then
                0x561111e8eb06b2e99695d519f0d3af3602267c165631390be6a48e7561c1867a0acf2373c76cee3
              else
                0x708c616bbf5cb8ebcc1c1f5d32faee8b243e7d6c02630f1b77475db098a53c47e46435d2b41504a
            else
              0x292752c4f158898a24006af8a327414785cc0e8a7c005a718664f7335ee57112523340a52242ab
      else
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x8597efc68984900257b5488a447d61626e7b8d151d32050e73d78e9046631b2390c2ca5f7da3b1
              else
                0x55bc71eefdaad2d4da70a67195a152a8abe8b5df3cfa66ddb2960cde44ec01095a003e11bc20f25
            else
              if c < 3 then
                0x52940a11eb78cdd8f363321ac000f254693c84bca373c86765a2d46e6227333ccd7487e257a19e5
              else
                if c < 4 then
                  0x77c22aae2138961d57034f57760f20b4da876789ca4288af8cd38a4f7c2aa747a3339cc37c55a06
                else
                  0x1d2f93a3992cb8da14f2bb6040e3d8f49386d6aab994ab8ce9e74f32f4e2195a50dea8f33319b2e
          else
            if c < 2 then
              if c < 1 then
                0x58d89e972be2f98cc3db5c87c43c877313522fee2e79711ea9eb0ddcf967faa80b738c38c017a63
              else
                0x525c580127a1131c44394541332675aab1dbf6c5bdf3dde3d28899787a0f57d2141b3ba173845b8
            else
              if c < 3 then
                0x3f69e027391cca18c58601f26f502dc1c9434aa2f1bda8b3869da0af1a4a178cab642579a1e9365
              else
                0x3e4c33b1e9072d44f15e4383618c424f8af65f6d6005ebd0ee76a7b1d2f13acf235398b4a133935
        else
          if b < 3 then
            if c < 1 then
              0x21b713b4b7b4a83fa25119295e894616ca16a03aeeb33956e381a090c5ebe5adf3b04851692267a
            else
              if c < 2 then
                0x3def957d4f287ab602095e065d8626d874e475ae55ab681c49b52b5f5c4aa282e4e4d5e8346aed7
              else
                0x413bdb57d5c705d31f113cfa99177d6f8ea9adb22d1998bd58a8f868dbe8f1147a8d6f19e258926
          else
            if b < 4 then
              if c < 1 then
                0x3baa658deaaf2292c5ad212a3ab3e4e26aa518f62e9ce9b25d5b0572c061df6824dd1f0323b65a9
              else
                0x2ab35fb329401083c6ec10dd3900cc9d3a925c281e8bdd637510b96d78d2afaab2b05b15c4b9653
            else
              0x1b88eb3345f14e93689b2602c5b74dd2c18363bcb9bba75dd85f2e460be423cac5a289a383e5363
  else
    if a < 11 then
      if a < 10 then
        if b < 2 then
          if b < 1 then
            if c < 2 then
              if c < 1 then
                0x26a3b579b6d292d92ad8774708f501aefd420f9f1f7c7318472c9802ace1d9c06bee86f9bd05f89
              else
                0x774beaeb9c9bac4cec097310f3262da4209f91710961f56b0a060fa4e024f8448c4f47667374e33
            else
              if c < 3 then
                0x65f35d280338f348f5295f1a04386787c40c62e74cd1be664e287277b3ba33d69ef0ed65e03a39e
              else
                0x6f000293b79d87f1401a61ab0acbbdab5a82a0af1ea7c963cdf8ea0a6e6ef64f897c19b86e2118f
          else
            if c < 1 then
              0x898e1ed4fb99e148d8cc204d2bd96279f418f86e8ee98af2a767f476ae45f1b3040ecf6cd3925
            else
              if c < 2 then
                0x4f312c47babd261c0278e0a37ab9a74d2581241485f25890751e5138c7a81433cb8f2800564f4ad
              else
                0x161b31e0bd073c90d982459cf399600bc43da1c9cc0d9e93be4230004a4b57ecd5fc84a6042895
        else
          if b < 3 then
            if c < 1 then
              0x4c4ae9eb2b41b38af3b15100603547ae37d2326a2f83e9523638694de6f923b5f09f93f95ee064f
            else
              0x59c3ec313f563e8c3a6aaacab5d36dc2939d41c3353b898f71df07928d3f7b27d6762a08a51b495
          else
            0x4c6da6280b40b9f1c4d15b0be431535783ac002d90b8123a9be29b880ca2b8b28b448032190c836
      else
        if b < 1 then
          if c < 1 then
            0xcc67191d6044811ef89a6bc1d2be04caeb1c9a34a99b07cf15b6c6b5e8acdcbb1236bc48d26d4e
          else
            if c < 2 then
              0x7a381b73aed9edd79af25b3de28dc915354ca70da0fa237c1699da319c762e73e3afd06f52385b8
            else
              0x52109e2447ac16dd65958a8acc3348cfa27debb62e1b25728616d922dc0481ea009392ea6f5c449
        else
          if b < 2 then
            if c < 1 then
              0x33ad2e1c1d66f5b1b8965c4e0cd8440a71803c5cb0e907217620a017604ee28919459386a521475
            else
              0x2948a35566f1d858e8e72830a292dc1c563915cea0caa62f3ebb9938782b7a08185b1a4e85b274f
          else
            0x21a18ba1b8d6e672493e54e089dfd992a01529d4eaede3b495d0e441575de4bc1eea2ec016c05cf
    else
      if a < 12 then
        if b < 1 then
          if c < 1 then
            0x6d830d5cf60fc052c90bbf5c2cc6be969b05485bebc5d55a44454b9771e2f07ef6e4f849133a79a
          else
            0x35b2ded05a0f5ce55b84bbda54400535583c9fc3c5f11bf7142b4139ce9e48cd8f5c422c8140d52
        else
          0x241b44946d7bcbca61b3093d98e56e86c7b39e91d616a1e4c2fa8543185f58b3140c70b49eb2781
      else
        0x6736b5b1931a31c0004e81e2d7b532f2ceac91a46e86b194bd3248c2ac6ee19065908776fb572eb

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 1152)) &&& 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 576)) &&& 0xffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff
  let x := (x ||| (x <<< 288)) &&& 0xffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff
  let x := (x ||| (x <<< 144)) &&& 0xfffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff000000000000000000000000000000000000fffff
  let x := (x ||| (x <<< 72)) &&& 0xffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff000000000000000000ffc000000000000000003ff
  let x := (x ||| (x <<< 36)) &&& 0x7c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f000000000f8000000007c000000003e000000001f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 31 41 31 68719476735 63 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 36 :=
  certifiedLie 31 41 31 68719476735 63 pick data valid

#print axioms TasakaFour.Packed.N036.iso
end TasakaFour.Packed.N036
