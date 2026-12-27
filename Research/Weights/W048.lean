import FourLieCertificate

/-! Kernel-checked witness for weight 48. -/
namespace TasakaFour.Packed.N048
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 18 :=
  if i < 84 then
    if i < 42 then
      if i < 21 then
        if i < 10 then
          if i < 5 then
            if i < 2 then
              if i < 1 then
                ⟨0,1,0,17,rfl⟩
              else
                ⟨0,1,1,16,rfl⟩
            else
              if i < 3 then
                ⟨0,1,2,15,rfl⟩
              else
                if i < 4 then
                  ⟨0,1,3,14,rfl⟩
                else
                  ⟨0,1,4,13,rfl⟩
          else
            if i < 7 then
              if i < 6 then
                ⟨0,1,5,12,rfl⟩
              else
                ⟨0,1,6,11,rfl⟩
            else
              if i < 8 then
                ⟨0,1,7,10,rfl⟩
              else
                if i < 9 then
                  ⟨0,1,8,9,rfl⟩
                else
                  ⟨0,1,9,8,rfl⟩
        else
          if i < 15 then
            if i < 12 then
              if i < 11 then
                ⟨0,1,10,7,rfl⟩
              else
                ⟨0,1,11,6,rfl⟩
            else
              if i < 13 then
                ⟨0,1,12,5,rfl⟩
              else
                if i < 14 then
                  ⟨0,1,13,4,rfl⟩
                else
                  ⟨0,1,14,3,rfl⟩
          else
            if i < 18 then
              if i < 16 then
                ⟨0,2,0,16,rfl⟩
              else
                if i < 17 then
                  ⟨0,2,1,15,rfl⟩
                else
                  ⟨0,2,2,14,rfl⟩
            else
              if i < 19 then
                ⟨0,2,3,13,rfl⟩
              else
                if i < 20 then
                  ⟨0,2,4,12,rfl⟩
                else
                  ⟨0,2,5,11,rfl⟩
      else
        if i < 31 then
          if i < 26 then
            if i < 23 then
              if i < 22 then
                ⟨0,2,6,10,rfl⟩
              else
                ⟨0,2,7,9,rfl⟩
            else
              if i < 24 then
                ⟨0,2,8,8,rfl⟩
              else
                if i < 25 then
                  ⟨0,2,9,7,rfl⟩
                else
                  ⟨0,2,10,6,rfl⟩
          else
            if i < 28 then
              if i < 27 then
                ⟨0,2,11,5,rfl⟩
              else
                ⟨0,2,12,4,rfl⟩
            else
              if i < 29 then
                ⟨0,2,13,3,rfl⟩
              else
                if i < 30 then
                  ⟨0,2,14,2,rfl⟩
                else
                  ⟨0,3,1,14,rfl⟩
        else
          if i < 36 then
            if i < 33 then
              if i < 32 then
                ⟨0,3,2,13,rfl⟩
              else
                ⟨0,3,3,12,rfl⟩
            else
              if i < 34 then
                ⟨0,3,4,11,rfl⟩
              else
                if i < 35 then
                  ⟨0,3,5,10,rfl⟩
                else
                  ⟨0,3,6,9,rfl⟩
          else
            if i < 39 then
              if i < 37 then
                ⟨0,3,7,8,rfl⟩
              else
                if i < 38 then
                  ⟨0,3,8,7,rfl⟩
                else
                  ⟨0,3,9,6,rfl⟩
            else
              if i < 40 then
                ⟨0,3,10,5,rfl⟩
              else
                if i < 41 then
                  ⟨0,3,11,4,rfl⟩
                else
                  ⟨0,3,12,3,rfl⟩
    else
      if i < 63 then
        if i < 52 then
          if i < 47 then
            if i < 44 then
              if i < 43 then
                ⟨0,4,0,14,rfl⟩
              else
                ⟨0,4,1,13,rfl⟩
            else
              if i < 45 then
                ⟨0,4,2,12,rfl⟩
              else
                if i < 46 then
                  ⟨0,4,3,11,rfl⟩
                else
                  ⟨0,4,4,10,rfl⟩
          else
            if i < 49 then
              if i < 48 then
                ⟨0,4,5,9,rfl⟩
              else
                ⟨0,4,6,8,rfl⟩
            else
              if i < 50 then
                ⟨0,4,7,7,rfl⟩
              else
                if i < 51 then
                  ⟨0,4,8,6,rfl⟩
                else
                  ⟨0,4,9,5,rfl⟩
        else
          if i < 57 then
            if i < 54 then
              if i < 53 then
                ⟨0,4,10,4,rfl⟩
              else
                ⟨0,4,11,3,rfl⟩
            else
              if i < 55 then
                ⟨0,4,12,2,rfl⟩
              else
                if i < 56 then
                  ⟨0,5,1,12,rfl⟩
                else
                  ⟨0,5,2,11,rfl⟩
          else
            if i < 60 then
              if i < 58 then
                ⟨0,5,3,10,rfl⟩
              else
                if i < 59 then
                  ⟨0,5,4,9,rfl⟩
                else
                  ⟨0,5,5,8,rfl⟩
            else
              if i < 61 then
                ⟨0,5,6,7,rfl⟩
              else
                if i < 62 then
                  ⟨0,5,7,6,rfl⟩
                else
                  ⟨0,5,8,5,rfl⟩
      else
        if i < 73 then
          if i < 68 then
            if i < 65 then
              if i < 64 then
                ⟨0,5,9,4,rfl⟩
              else
                ⟨0,5,10,3,rfl⟩
            else
              if i < 66 then
                ⟨0,5,11,2,rfl⟩
              else
                if i < 67 then
                  ⟨0,6,1,11,rfl⟩
                else
                  ⟨0,6,2,10,rfl⟩
          else
            if i < 70 then
              if i < 69 then
                ⟨0,6,3,9,rfl⟩
              else
                ⟨0,6,4,8,rfl⟩
            else
              if i < 71 then
                ⟨0,6,5,7,rfl⟩
              else
                if i < 72 then
                  ⟨0,6,6,6,rfl⟩
                else
                  ⟨0,6,7,5,rfl⟩
        else
          if i < 78 then
            if i < 75 then
              if i < 74 then
                ⟨0,6,8,4,rfl⟩
              else
                ⟨0,6,9,3,rfl⟩
            else
              if i < 76 then
                ⟨0,6,10,2,rfl⟩
              else
                if i < 77 then
                  ⟨0,7,1,10,rfl⟩
                else
                  ⟨0,7,2,9,rfl⟩
          else
            if i < 81 then
              if i < 79 then
                ⟨0,7,3,8,rfl⟩
              else
                if i < 80 then
                  ⟨0,7,4,7,rfl⟩
                else
                  ⟨0,7,5,6,rfl⟩
            else
              if i < 82 then
                ⟨0,7,6,5,rfl⟩
              else
                if i < 83 then
                  ⟨0,7,7,4,rfl⟩
                else
                  ⟨0,7,8,3,rfl⟩
  else
    if i < 126 then
      if i < 105 then
        if i < 94 then
          if i < 89 then
            if i < 86 then
              if i < 85 then
                ⟨0,7,9,2,rfl⟩
              else
                ⟨0,8,2,8,rfl⟩
            else
              if i < 87 then
                ⟨0,8,3,7,rfl⟩
              else
                if i < 88 then
                  ⟨0,8,4,6,rfl⟩
                else
                  ⟨0,8,5,5,rfl⟩
          else
            if i < 91 then
              if i < 90 then
                ⟨0,8,6,4,rfl⟩
              else
                ⟨0,8,7,3,rfl⟩
            else
              if i < 92 then
                ⟨0,8,8,2,rfl⟩
              else
                if i < 93 then
                  ⟨0,8,10,0,rfl⟩
                else
                  ⟨0,9,2,7,rfl⟩
        else
          if i < 99 then
            if i < 96 then
              if i < 95 then
                ⟨0,9,3,6,rfl⟩
              else
                ⟨0,9,4,5,rfl⟩
            else
              if i < 97 then
                ⟨0,9,5,4,rfl⟩
              else
                if i < 98 then
                  ⟨0,9,6,3,rfl⟩
                else
                  ⟨0,10,0,8,rfl⟩
          else
            if i < 102 then
              if i < 100 then
                ⟨0,10,2,6,rfl⟩
              else
                if i < 101 then
                  ⟨0,10,3,5,rfl⟩
                else
                  ⟨0,10,4,4,rfl⟩
            else
              if i < 103 then
                ⟨0,10,5,3,rfl⟩
              else
                if i < 104 then
                  ⟨0,10,6,2,rfl⟩
                else
                  ⟨0,11,2,5,rfl⟩
      else
        if i < 115 then
          if i < 110 then
            if i < 107 then
              if i < 106 then
                ⟨0,11,3,4,rfl⟩
              else
                ⟨0,11,4,3,rfl⟩
            else
              if i < 108 then
                ⟨0,11,5,2,rfl⟩
              else
                if i < 109 then
                  ⟨0,12,2,4,rfl⟩
                else
                  ⟨0,12,3,3,rfl⟩
          else
            if i < 112 then
              if i < 111 then
                ⟨0,12,4,2,rfl⟩
              else
                ⟨1,3,1,13,rfl⟩
            else
              if i < 113 then
                ⟨1,3,2,12,rfl⟩
              else
                if i < 114 then
                  ⟨1,3,3,11,rfl⟩
                else
                  ⟨1,3,4,10,rfl⟩
        else
          if i < 120 then
            if i < 117 then
              if i < 116 then
                ⟨1,3,5,9,rfl⟩
              else
                ⟨1,3,6,8,rfl⟩
            else
              if i < 118 then
                ⟨1,3,7,7,rfl⟩
              else
                if i < 119 then
                  ⟨1,3,8,6,rfl⟩
                else
                  ⟨1,3,9,5,rfl⟩
          else
            if i < 123 then
              if i < 121 then
                ⟨1,3,10,4,rfl⟩
              else
                if i < 122 then
                  ⟨1,3,11,3,rfl⟩
                else
                  ⟨1,4,2,11,rfl⟩
            else
              if i < 124 then
                ⟨1,4,3,10,rfl⟩
              else
                if i < 125 then
                  ⟨1,4,4,9,rfl⟩
                else
                  ⟨1,4,5,8,rfl⟩
    else
      if i < 147 then
        if i < 136 then
          if i < 131 then
            if i < 128 then
              if i < 127 then
                ⟨1,4,6,7,rfl⟩
              else
                ⟨1,4,7,6,rfl⟩
            else
              if i < 129 then
                ⟨1,4,8,5,rfl⟩
              else
                if i < 130 then
                  ⟨1,4,9,4,rfl⟩
                else
                  ⟨1,4,10,3,rfl⟩
          else
            if i < 133 then
              if i < 132 then
                ⟨1,5,2,10,rfl⟩
              else
                ⟨1,5,3,9,rfl⟩
            else
              if i < 134 then
                ⟨1,5,4,8,rfl⟩
              else
                if i < 135 then
                  ⟨1,5,5,7,rfl⟩
                else
                  ⟨1,5,6,6,rfl⟩
        else
          if i < 141 then
            if i < 138 then
              if i < 137 then
                ⟨1,5,7,5,rfl⟩
              else
                ⟨1,5,8,4,rfl⟩
            else
              if i < 139 then
                ⟨1,5,9,3,rfl⟩
              else
                if i < 140 then
                  ⟨1,6,2,9,rfl⟩
                else
                  ⟨1,6,3,8,rfl⟩
          else
            if i < 144 then
              if i < 142 then
                ⟨1,6,4,7,rfl⟩
              else
                if i < 143 then
                  ⟨1,6,5,6,rfl⟩
                else
                  ⟨1,6,6,5,rfl⟩
            else
              if i < 145 then
                ⟨1,6,7,4,rfl⟩
              else
                if i < 146 then
                  ⟨1,6,8,3,rfl⟩
                else
                  ⟨1,7,3,7,rfl⟩
      else
        if i < 158 then
          if i < 152 then
            if i < 149 then
              if i < 148 then
                ⟨1,7,4,6,rfl⟩
              else
                ⟨1,7,5,5,rfl⟩
            else
              if i < 150 then
                ⟨1,7,6,4,rfl⟩
              else
                if i < 151 then
                  ⟨1,7,7,3,rfl⟩
                else
                  ⟨1,7,8,2,rfl⟩
          else
            if i < 155 then
              if i < 153 then
                ⟨1,8,2,7,rfl⟩
              else
                if i < 154 then
                  ⟨1,8,3,6,rfl⟩
                else
                  ⟨1,8,4,5,rfl⟩
            else
              if i < 156 then
                ⟨1,8,5,4,rfl⟩
              else
                if i < 157 then
                  ⟨1,9,3,5,rfl⟩
                else
                  ⟨1,9,4,4,rfl⟩
        else
          if i < 163 then
            if i < 160 then
              if i < 159 then
                ⟨1,9,5,3,rfl⟩
              else
                ⟨1,10,3,4,rfl⟩
            else
              if i < 161 then
                ⟨2,5,3,8,rfl⟩
              else
                if i < 162 then
                  ⟨2,5,4,7,rfl⟩
                else
                  ⟨2,5,5,6,rfl⟩
          else
            if i < 166 then
              if i < 164 then
                ⟨2,5,6,5,rfl⟩
              else
                if i < 165 then
                  ⟨2,5,7,4,rfl⟩
                else
                  ⟨2,6,4,6,rfl⟩
            else
              if i < 167 then
                ⟨2,6,5,5,rfl⟩
              else
                if i < 168 then
                  ⟨2,6,6,4,rfl⟩
                else
                  ⟨2,6,7,3,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 13 then
    if a < 10 then
      if a < 9 then
        0x0
      else
        if b < 8 then
          if b < 7 then
            0x0
          else
            if c < 2 then
              0x0
            else
              0x1811242389105a8239db8d28d34570e951f9a60c97999582c5a054c876640d40a3690120852d40046656530278a509b28c4485d9a4d1dd6d74ce69d8d335458b626447350548084a176e43d794708d94c519497563a169d86991c888b5d63500541d14dd85d992a511e51e009549736944f94fa9814b01b1429c76c0763916
        else
          if b < 9 then
            if c < 1 then
              0x123414e489aa0e9df5655a9a0868274184d71745175825a74e3242973dd1d7644a551c511924782a35e0929867d14634a456612849520b08296450268e3159c089909c84c9266e5365097463267185a4e4d22da40e95e0540a15918882cda48a6676439f40c2ce15c35636882540871d91b85f0095a45581cf3245aa91f15f
            else
              0x39d66001229de81a0c7a6642704a24090d85316050318d2d88225d035214d2a9568a951dc5a01241c951172205d74a706a6a31a64876761c1df14634524e90a51310ca4a5ce2c13c51a38e974e26638b0948081df75f7d46181272a464d46778141461a99e4a24a32296956a420f9c5196a591ce3da7d351998d39c9995c9
          else
            0x695920525e1dfa516698cb29b7663d374971294d56906195074356070640e1d71070aa8863cc8212637e16dc6cc9cb25f50690c3c35944411a7582a237d498ea2421c6e25105945916970118599d18d29a130c8251873e425ca6680028045f94a4112522a97a43d390d9a358c11785e1869e3a8f7673687a388f725756052
    else
      if a < 11 then
        if b < 4 then
          if b < 2 then
            if b < 1 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x1115178c4de8e64c96aa7c98a676a24aa5d19f1a7095a8a8625cc05c2c36d70a41206d17189608d17578c01579d304fa624db6cb00d7a51a26947c47d42074846140801ca5c024a4c61878de1dd9a155180415e8a4a146925e445a4e489172776844d3620685ea7e09032db01921a35a2917203608450414e23818684dca55
                  else
                    0x58927945e28da41f0873c50d511a64da030e15a75454588568e15587102524d18550a75e199c982aa83da5a57a41d41674015a474f9527a76e498b7d36625081472e371e96672a4660cea695277d16631a460681b545883a523266a86da00405139998574b8a41639a305d41c09e90542561a80e30b1804da5cc75a1605c6
                else
                  if c < 3 then
                    0x237c440da9529b61c3c61d385d995a416494567513561a89197a284c1a444d21484d2e301064d4212648414e92099163a161e3aa5092481aa3e838c6ca196a256985994226d97c87142035c82877a26208989e29641dc54a6172440d60571176909e595405744c2193d189988521d1d3a1474f0625a20c769d20991f893a16
                  else
                    0x244197969660a4a2159b4265169cf0874513a53d559e3d38c42243d452940a3c87cf4d85dd5d56d2017a227682967188ce96244650f85e6d9aa01068140995a3a9e08e311a0f5aa20780c74c5e68d218e04e05a0c06455422521de2e22502c165aa482e311091aa8349e8a48d314a98195f30f647708aa2a9a65741920c055
              else
                if c < 6 then
                  if c < 5 then
                    0x158c559d0c51232e36e98c4299a8d4e0307a1a5c725ea0b4619de5266401180113df14f0a86d21131da49298859d894950a609254893006173617dc29579a50279762244e89f14d99b44286559c0955181dd26091065989f61336345c3e1a406aa20aa8145739b5587e5a0a128a698c88e4456087a4c9a09e74e255994f296
                  else
                    0x1e297654a615191082ce55d1c78232d41d05c479a06a6d66dc821312a883a935792828e8c70a064daa86653e625d80b1297c16ce29b1679651e9a8318736481160014675098c9c46a140b7293955d29e6040a085e60d8a8a2c2162a677869935619847c1693a0b4a674d412a155209063a23d76067804cc3989032465d450d
                else
                  if c < 7 then
                    0xa4118467a00d14ea8a729770639b9c64677d62d83db7197da5e51a78442e984a4522098918da2585cd38d4420841574553673a22ce21e8840978df2a21c9aa45cf7441007293528df46881740f64871ea54a110220481ea60e28aa286a171591a8dda8e15c15189265ba0d3252996ce54e28335ba433dd58d00a84301b758
                  else
                    if c < 8 then
                      0xb9237c100994c25722658694d81811b2a87254e48c21610623264aa0045519069e0aa71d850d21ca965cd25330519c1145500670592d73de0512202df6938d90e28019015943e77cb6e928715f5a3a502d568c8081a58156291d1a423a72151c56de0863a2259a8f1ca00d20359a58e1e6a4d49659c50a71521a322053509
                    else
                      0x2721939211044a61d8511041839a2a970d7811a9505941078329b11896129384b68044594510d7e90c345b29600a24c70b8c80883d58e67cd49c0501d81116477831c189648f5dea898852a90d76c8a298840556285882d258b6525617a3919a6388f9563183a9a996d0a847c9a834639207cc49188d55328d52134c360850
            else
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0xf3524c075482839d60c98c5023253120022475a730229945729d760467a1f544a5a00b1e766235400f1510e311b6445a5483389508a6802289880c5a10ca6e85059e46467809cc204a9b29449658201368e3cd5e37856c01e95455170647899c09cd1283c57415c18680a561c20e11b1d49134df19350064862556864f703
                  else
                    0x1475c31e24e42275a0a029e8a41d701938e3623804a589506a8146557568e01cb80719e3cb4aa35b4829974926872428584979006a71a486066404b75776478405315d3804080243203605db0a52133e368b1158056428de5994d86d75c339d923644319305960a6a6db5159274071899c685178f06354808421030ba6009c
                else
                  if c < 3 then
                    0x50df4944d679e5cf3e10de4a375b2c19081960ce88201b30b0cd38d44228621b25689315040d5061651598561462a90110222980192ca11d8152801113684186459de34b55899f30c7ce1a61104e89d82247d35464039210c8a4e695aa13e92987509048289a060445d11d71935d4668405839d9963196a6730d45234528a
                  else
                    0x1e3a299da114000c154b1905914452a74dda935c19d949c41f11370541c11e1580650927828c4a1039f3cd2c369128631080baa13c3653861a449c15da1406284a934c21881129134faa810e1891d23a28906072e51c29a97179aa3901d89e56516014c88896163124a585b91300689f5033c991a72a9a73026ca1008de303
              else
                if c < 6 then
                  if c < 5 then
                    0x146d50e86813a648c7d4a020e86cd9a974498d91f2208ca408aa76e11681ce3848c175125199469270470f70e2a016a9655208cc952a4a64516709f04a8187d244b11514755222650b1e8a1b35e25a6c89561c95673a710844f36521411a7ea95f2837caa6349005c54a0cb3aa0607e34963e40e62805554c22e8201597a10
                  else
                    0x245439518e051002811a31ea178003c7381a079e24814510aa26001b65e54531b80614c08776731a80610086811a62960d6219276826db54c6970ce3138261e54096401a39988132e9a20197a2420180438155f35a7c0992600a4a4d789d2c4a9352339871c30a027464124922a113c92df1636158c80c29520da4c89c60c6
                else
                  if c < 7 then
                    0x298b64c80e24d7591456226507c03c03d955000408560da531c84c175e7c930924378e6654623590949d28e176240328c9587601dda404a834a41189178620a19790415e0618c889351889b7e26cb5419296454a266260d7a696a9e53816945083cd9cf0e09c628a4c43e019e846a212e25847499de1c92d222a2239ca5a7
                  else
                    0x1316950208188f44955135648545ca1094585431e2a741c5e902a5c31d66563911cc0175d1368a8e0886549e724448130da1698918e3123d71aa69c21f9993dda093dca5381c12698b18d2204dc79498721d1986cf9c94e08cf3689aa40d7861827104a11454cc3063a760d2d73077625d53d12002d67528cc19158c725481
          else
            if b < 3 then
              if c < 3 then
                if c < 1 then
                  0x47d3a2684a1e36d431c6827921430408de9d175426921d5d95066522d89c924202058645b9df39d4179cf0dd9e059c40924288ba90526524a4a39169201194b2875d792149f09c6e88024603d38e669f5e24a391931d11061e7a02cb7105a29df7e262524726a38d85a6c320d0690195903cc7a319009e5d799f005751681
                else
                  if c < 2 then
                    0x628116090c219a5e4034234015903110d43834938a67102d3a62985228a580600aa94200b40350822a99d18e6e982542991028e0ca21f8255588cda824c67151243db30ea6501c00428f70d38a6dc02424b9215477c218931149c14481f40d34652589e95409f6039cf1e62934102a37cb1cea230a140c34c5c49cb1876a9
                  else
                    0x675075d3c52042516915cf68398868240948a14d4e68a09458573022a730270e9c16c656231211a21929b3ea95c44c18e22310b51d4037e03254506e52924c19cd40b2827d30e7a903e70e961149179339a3a07c55634585dd9c83e02463c02c75e8a8e6469e39616125c5a220e515858d1947c59267aa54838310baa1815
              else
                if c < 5 then
                  if c < 4 then
                    0x206c830968014618319a69291e8218154833685888573291438672da0229cca682899c210a81682a14c05b6015868c2a4c9c602a2d210b6169605e82273aa0649a0364785249347a87a9d0c8a82250409883388167a5999965800b25b6d008171c6e479a8689a27284943c702635935696862118758d60428932636720085a
                  else
                    0x1155e9074a0059a5a78325b5e23d049110768005aa9654069f15b2060136497272061442c154e4169923219de00c70664d99b1d329e6d460f4813e07da04a54e9a67e25059c1a5c96545962481120615ca676a70df1a95ca2d5a621cb105a11a1e5872957e88dc3d03a98844a41a729f1294161613a60903168a51de5c1258
                else
                  if c < 6 then
                    0x2690a68c6213545686826429d05d01287e76912dd04381c2c00e1390269a4b51460e0ea72054ca4a6c87db5a31469e64622179549a14cb8240989467429662d00d95226c34c9a15946a02316a1c72a9176241991d120b52188085c04a2420001a675d92569192025b6231c88ea987a9ba6908056a5882233174939c999d729
                  else
                    0x1461749858f2cc7df8521d856a5a251091704c2e5910a8239ca5f0d194235564f62984e10b9d42e640a5e59a88807259a498f2e05d5648a611112a69824137129c778f9423231db8c95993665d08ea36434224a9a3a5761b34d86a2131d119691aa072848054e2505a5850418e9901251186d13112065cf9811d5548508811
            else
              if c < 3 then
                if c < 1 then
                  0xc7977079058e27010cd5d53c78241e061aa66a9191385f8a46903591e92c03660458d56860e799e25414450d28866788d36579b7cb8dea5a2d676a7538057aa74e00c2d60d22531cf9d50919961513637678aa02242426a98ba283d876941e38b39332254450c2e985a0897d695058d1dc845711098228a5e6ca48a24c0ce
                else
                  if c < 2 then
                    0x1344474d11b1d798f6dc89389d1866c62a264360b94748d1631158672cc6288137120e2196409a1b7106454051e648a4c40c094a8d6a21582a8e0423173263a05e36dd50295a2a849e98242962aa5aa5c4e95917640dd19c34ca0d8cd00c9284435499048579897de61f4a254c7503ca74789959606248e74d24f2835c9a50
                  else
                    0xf9cc9e72812121484055ca2465d30cf41b1cc76726734f99215184420b1644e09d93117c03800d38d28e505b2e88433231aa4962c31865dc2e91a97561933a88a52cb6606587806415e41859655d28dc84d14c1a440f454a5b5cf6d64da3d14c511b0c40a824e3553141c95a10d03d45a065e08a3660538207173cc462762
              else
                if c < 4 then
                  0x2804768320d65371f3dfa21a8401ba5214f25b0110e62671c548249d1c774b2e401d04ea4e11772344762449811a3201a099428d55e39b5104a30041179ca8d229f4c64d14913e3162a570d539b78786901d2aa09d58b90d7410578803c951b19404f8243206894db31d1c211d89f3884439db55d3d148b5c11012a0a4d1a8
                else
                  if c < 5 then
                    0x264108946872e3a5f1e638471651245aa986194e21a1a8508e74376899e5410cd3210868a058f00a6d3a1420965d1c682040a19756745e00e7ca91709e2286a206a68c8cc6e72261a29d228461c34e6da01678b30a6a60d950fa120267827664a14e10514e10dd90a5e33271236a22ea82a5141dc98036471f78658e1665a2
                  else
                    0x86d678e40945a90d0e81dc3c770914f1a66631c9aa55518d5297a2474e1c07938e592544f08d9540a49a695e66722129f30272a4de1a121d2d33051938558946d32da0c31ca08e9a65ea4636241632820858405108ea04b7503dd4c259a0832519033c218e7da7e26d46d884f5a54e109198002724f207a486e335f8cba62
        else
          if b < 6 then
            if b < 5 then
              if c < 2 then
                if c < 1 then
                  0xc14913672943cc809a9d10a2da0dc9d81280c975471115465c5a62cb5010693234493cd1298c025e3e83e508e4e43e06960496532db5d099b9679662413140ca8cc98604f8a05047081842a5a1f643a126894c3a5244068e01521268fa5918f80c3574c79978a32e726a6ca5589086546944d068394e18b6980225a00a6
                else
                  0xc0df4106856aa81331888e0c34613680a690c51111f2a465190688581c56831ba4a01daa036a3594cc46391e0c280b66739589ca8319f4649df84171b6956185c598999f8a64d065b9dd8a098b0967278487958161ea30c1479ce69e40b99a5e536a7e996539904a108aa002aa0c381562821a8fa4404c71691f04616429d
              else
                if c < 3 then
                  0x1e5e11e075030da905cf90d69c31451b85da9186114029d4e5a9792776141b41b3da4d77ca11935175a74e44470920aa4741d20d3cc5a900e49ba5a1e61e786261aa8a3de7c035f2982da2de3c6a4a3ea60b74e1a3a1f59e9d53c43642681448007636e98182177484137124e91db79a66430a5e180e6022e8a013227606de
                else
                  if c < 4 then
                    0xd0df11e7998cb3224693cba828c6a1375e8619d560da49a654e23c35156e204a80280b1a18dc8a23048e79416859de1ce0173c794f58438070526935ca071535cb01908211068764944c68e6e028a42525c0ca258a8c725a114935dd2d565d3a08174ce210864906360a539a69002668a0a442069109a5650863663514362
                  else
                    0x174971e49cc155a597950228a18992633239525481939cb2dd2a24183605538d695f2618dd6047e884e9de8e02aa0a330fa4e5a10c468744f05e2459dd55e5243832c99d01993a53228c8a550d384574a6a934d36024f09d5a76097a03a3017a638227d05a9a1f306a527c304a74c6565993218e70da74e8a70c8725251925
            else
              if c < 2 then
                if c < 1 then
                  0x831702628488321ca2954a2485df14b21d01f10d40d28b94fa458a50883686877018230a62e2515010a9fa9d08998d3559c620c29a44b7076ca71c5cc21d0c13637aa1db7ea9017e79c868a3c40d320818614689d50448a79724c7d54dd78b80289665b64e14935c9ce4da3c24d055f79e75b5db9047928a56e1a8e2164c2
                else
                  0x93121a06834082cf6d465f08189b96a1a77229d134378075e20e9a329444d661a860c77ea4ca2892880e005e7e33cf7a49c0912a611192020d712751266581c00b86218a0086d716282430b52555b1066806cc2c65d7a1b99619e6aa98678e5812022e869664436a90a25ea1d2605083614d38a04a254544c769692725962
              else
                if c < 3 then
                  0x1d94a11e08a0289c16692d4a539656074df4cb44a64d41865069755f84f8182a459d02550201648e05d7a7a91a1430d9e364f3e691a4220d5a095dc3606c9a5d7293cf8491c49c78a2a4881c32916989f29a5cd0e83e29d08e44803646123408130d664f50f99b39c64a5e814a15e15c0279660d428580d2643e85e811da94
                else
                  0x90231595509c165d41b05501e4969531071e63645da268242a8c25da2949ca6521a48e5e25a17c80817a16a570e7202a92e1aa18e38922d411b0a080a38c5a75d854194c3909cfa1c3a43e9a053db19075f3160e66d1a1c05a7440458a54d870a7cc6572c23256c0a8106588a7e7a5261a5403a08a848e14f21b549082a17
          else
            if b < 7 then
              if c < 1 then
                0x1c79c98492198858001856a3123812c69cc3cea0b6cd51fa6879a8d470ea480a024469451465c48d112aa336494ea0e08d3815275d66846534a900294c40d2588549cc00d7c7a9915d58d6e95de7e5a8ca0d5e77631cf14d5668cb6248e615b8de8d58db48982101b4e515751a19e0a72dca0648494a20936a41b50e466147
              else
                if c < 2 then
                  0x179c400d9a389268b20454ba1f3d464242299744e81f7dc14f1293a17dc319a2144b4562a2a4208980101d82584370432696269e99f04e9a821712a2936158a58e620d38461146661619b09b9ca6d28460e925a2579c44c999b35d61e5d55564c871810665209d60e0117581503963e184a15208560d38c0d28d884b868051
                else
                  0xd301784a9e85d3280cb4e514c4e109d5aa1947d88031ce149a8d1a90c97983289cd98b0e82675cb4a789862744d38e94514b49a10e5ea2687851802463d7a546e68122097e50079d63200405406a001c2232527d821f46a1590092534de18394f6ce14316846118b05644a9a118aa0c98f7a59aa01e5a67d206194801b367
            else
              if b < 8 then
                if c < 1 then
                  0x309868b84339122902a9c758b16506410c8d45638241440e489f1838a50ce8cd81b60ca951dca0b98ba27909a1e0665d920790506158b2419091615165db6a15471835de8d958702a31d210642a8154e6c848b2453805cb5d49937648433150614472094d31d024b2427d509b18959e42938f504386661204998a4e824648
                else
                  0x1672a9236814c66274923a921da4c4a39d5a4160885a02a39d5417941867d8a9129f3955cd3e40ea9503093a68991a899718c5803cf7410120e62172da6d44068841236e75661e5a2995771894424210455d0105e45471df0e02a86a64a9a4139521e1084295891648e3a268ca08860a6d57533e74a49655c264d94188e8d1
              else
                0x206598c305f09611979101635111da5c0da25a2807d21ea29e5d32d8a4b0c179874201c08d2816a049a82771c12a1445480225173251c350c9e976a94b7176597240cc6db5520582d92658c02d961350d61c9c665d59a4ea5e93d57132a831c095508285a2342a1dca215a339476790700a76221ca1275030054231234a4d1
      else
        if a < 12 then
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x250a059d30d59f6c06a81e84d2860402a1d0a570b06652992056975e50e6ce95f11c8295c31e100538738e70b5089c1a657193dc0aa58a321501a2655b3009da89100914d5438870412cd29871f8e669b3d8a5d45804039880705249288ea5448660359da442dc7d60051e44db95984765575576149160f24794016221c9e6
                    else
                      0x1b31930e4870846c969665ca449835e419418468390629478f4520d2783a154a10cc99925a25b9e86c24a86448c34e260d4aa18049415c85ca4f3438630209e58683677a228c0d419974d4932956cb929117a636e53038a95556d19e3559a113c59a4a5039b52886621f7d8629a6745d8629644014092827cb892796986114
                  else
                    if c < 3 then
                      0x1444920460c66960205098c35c8d334d3c01e21546a77932c30cd76434c0dca12a0782731498da9801058b32694f25e5da9001a59c3359a0378f3142df20b2606a54ea50b3a458a65624794e4049905067a495822279848202954675a70a75e1e20461d37804a9a1b61e8522508012a1aa686a26850c9e610e4865445823c2
                    else
                      0x125082a53c954f0d88940828db3d081a2029cb6d91c382998e0dea5839600c45496119250065826134f4610251dc56118d1a489b3a3a0e71361878811f804709a5e8138427d9060965a564251c778c09b85e5580678df1254661d42436d546014e898197a456d90908ce1868d06099a97c434842940294929d0512c46dd32a
                else
                  if c < 6 then
                    if c < 5 then
                      0x1a84896886359a5818286d52cc3e05601e884a9a058775640750d8d75074047d3916a8765898b0192e64920aa707085a8a7869428542671052401438c239491a8cfa135895a99c02935cc0494582552d55133544d25d654184d720aa84122803c221b6d0199245a5262079d3e34118c26637d81c5498822a4120d6df1e7558
                    else
                      0x1d69d64149d50718405f74c49930054d64a7c96980a211c6c75485206465845d01a30cb08a301245a9d78378b7a736494891f8195179957144db54608e2c21216c0a9216212535b89f6c18a166866095f5884975c300195c8e53171996568d049d85d0d53d16c91205875653e86081d802965fa8c50b9cf50569e89c91e255
                  else
                    if c < 7 then
                      0x16cf59650f31b6266976ca51c85c00985340569094e46888da6880e1081494e944d1871cd19290228475aa100c5a8a86641519f04804700a49e7a9a878c52476a1251a4e7cc9516048e599c59d9c85067e60542135106038937144910a84173907167526cf84258b08118f11739f30314d19ba6098d49a6657d8103306519
                    else
                      0x1770834f05031f4c04e10d349348745b61e30b34814ca5344d3a154f4618467881107486e87985d799089c444210a4e2a09601499c5a6939019a2ce366061412a925894ce4d240f2873a4484007a4102320b54f14908fa656db8281d9917aaa66178d9d31dc59758455f95d5a87d17441074537918caa920610d33677e41e8
              else
                if c < 3 then
                  if c < 1 then
                    0x22057684503a0e31755505862340e7c1a8492105424884b0c758061e9917091a259d225948a835515165cb2cf90ca48a8509f24c9025ca0013163405a57467e74c589c16104518229580e18e74d2d240e0c851b25e55b9281a37d07d87006e604e4518c332559490a0a6a0401908c1998909988d930138c72a31a348846650
                  else
                    if c < 2 then
                      0x201c74b4645898075c39e935462582798f3407e14c296851b2956a204621424f61124d01e962584a191c529d68e8da50ca906a4596a270475243825d134b26a75a2095dc9871e032904719d7672992982519c67aa090300700118a21760a509223491ce6c2a839005c70a58a62c844e3e84a959381f48e49b54e79d00855c
                    else
                      0x13950937821109857041488c7a5251f1a15c97ea0986197a9a280111e52c99d94226a775a4a63041a08672921dd88362350f9666103d21486e05cbaa67a04e131529434256060049f926a212298e66e1a878420907467897d9a4336a9e528e49058c2671189530a72699617a7a1a30810294259b05a68362140a599815387
                else
                  if c < 5 then
                    if c < 4 then
                      0x2a5294d91478606e136201e5dd7677aa5a70e56582292638c42df7e3a045c010d8e16402031939c155d2ea165a1050f6063a77d96d56cea1430811540622469f0905a955e7a53d3a5172280d3a53a57a9258149a265153456453dd290a1592a9104a141c10b11ca0276895424a06928985b8de8c97110a829476209f224185
                    else
                      0x21914a1344901c8421c89c286965325858619845a02371938e4271400214577ce8c019664c1ea60914564b5dd99b31a55b2a802515082866660169f99e753a4665709229e38f4a74c610eaa600614399156352229a7c0a157ea01328b0537d876a7d580b84400c2ea6d234c4c001c9867583d23ca29a3e189c59a3810a79c2
                  else
                    if c < 6 then
                      0x1f24072794558a1903819d79c941e4d6414a445a40a47238554e800729f34b51b5501c9a4991a45f2e93634801dba231e8659484a8e1de4d790055360145f0e28e57606236863cd212a0c44b0023003a549299b06721002154c64e78b85798606a7c07c28e03da1d009751894f84f7ca96601b9c3127946a1389935d550099
                    else
                      0x130878840a40989dc05f00560d2164226036118831dea675c288b19a3217637d19a45520d21cf0112827a361948e21c1a7196a826044d870744f55489c81f94820f1140979d09495d86417c909a9e400a28d300a863937d38115527c8a5d9a698919981a0100ce84f0e88d350434a88f0234c909060a74b7115ca45985a14c
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x177c13618a41277440a11e05ca1de5109d92161547235d54a89e10832891c470b8aaa407e118738758f325818898a2a4895186575574964e69d47072c471861215f7104db69915f45522540e32450f65604f70731f817465a053e654259a49c8db4927503676654965126160537649ce8610d68539199aa18b6c6323292462
                  else
                    if c < 2 then
                      0x1b8833823c8a807a19477a54cb4d14e514094f2c3a9854b3e4a5745919610574642925c21f6970248a270c2a444120c1234202196a79482a28602146caa090255e0a0465c98f6035da72690a1e456021306484ea0e0217470172c354a744a8075f5e8a61a612847813103cb7d1958a861a50086d22464113c64d559e04f15c
                    else
                      0x20470c156474d71c06126a7c238699395350c2db6e99412978a41837a54cd18d5a31e52c885f94ba1a4dd98720c9a0254a531970a87460d60ca3c68e0a1fa53985560a230c7408a8f35574095a36a04798d285a8a35b8a414d7e56140194064205c54d8707157054591a49a8a72531a29889289e3042c905f30b31d9ca2e5
                else
                  if c < 4 then
                    0x286a30590cca0f72078572125b0916e63a55e4489a2566a90005e1917d69e1a48267a255e6246959aa73896e06cd90714171e865a8712996960899a89e79008d34930a2d39d651770e75d9809841800977cf30e85c9005111852426080214616941292da7e54e919299404f8c31635da5a225f51f09562a05d1e3026506784
                  else
                    if c < 5 then
                      0x1e00d1e76da2d66aa4525120c601d9db95d9a61a57e978f351927a1c48450429e3257e439c6a47968695cb34016a02a9887a88615638cf3d7a1b65121a5e60d001d48d6016d13d319f49918c62a784522306903205820265a128459896d995b4c92949c858905f84d00a2082144620d8997a512842993d09947e8549755a0e
                    else
                      0x1b0a3022660a143c93a2953403758591a147a73e134d8a031ea8371524d0e30c638145c4d375e66305305d0d80db04070040945a1c75938e798f59da8104ea1a51c64b5ca08671959e32179d40392589f19b65701e10e12006a7e476a59d225a9d7818538428cc72281b1d7660a620a51862576842834c561a6475a44e7184
              else
                if c < 2 then
                  if c < 1 then
                    0x205da4083556996cf4444c89a511241d7044e399a7425653683441688d05800a85c260e1ce6a57d2705815a8720d94710f0d3495242a109d52607e484fa5e1d70158822927942904027d575261208b79855c66025126931900a6941a28a602369f4c948804fa8ea108d221c5a905042560fa085e324faa75cf964a4475e194
                  else
                    0x1f980a856ea90e4e08680e92a88545a34c499361b8d091c3271a28a73802e06e121c59a7657055567031986929504c042671fa937db8a5a1d58f94878c48c6959dc3509620e075f1cd09ea1e7c8a9301a89e21134d0e705aa4f5ce08e4c765a79c0e1a596e92519cb7073931912068df7956a08c19e70993288e52a8912689
                else
                  if c < 3 then
                    0xf903240a5b5e338f71e5430207015522dc7073127cf1dd88f3985295692542677a8944589a042208c52d5a0c3a009c4cc7e00551938577835a205225b49174c55f90e3cd500aa04127a260829a54d61a5a95632e43193456d268e76770301e88f8879835dd2493caa574223893dd129a6310b85884671894725f490826683
                  else
                    if c < 4 then
                      0x127cb886a1c8c50073a07163242615c04ea29c8cd6d53df30f04a40764498999516a2416d6aa6aa664428509452620759c0d9183a874ca2d8a1c3ea05b9c645126565d80b7578253533a25a698351e0d9a1579284f5c521461aa16a1919700861206984184d9054919c3281469a8c3d7503555a9114fa8a967a2a252921157
                    else
                      0x170483c89d712671f720029919065783217a1f0a27904154d68433628e51540a378b05280b956061a9e0c07216270d520f8e30a44413d406a56078809906881d949a49a990e155168d2c52c584b1545889582c674f01014e8df40f6db5174a279b1535d52a93530435d47250ea7830dd05981072a0c79a9288a091283644dc
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0x166da619a652dd3583e94204a83c77d479536076599d5cf3a1a5b5291c6644987a8a0c64d781d45c72994b6d86a32a450191b4082861ea45b1202664a55d949e3ca5585184011800444602df6278532506d659354e3cc257a4a84f7df08c0918971d254c94418254f61668500b9030e15597d74eaaa754098d9e55e574288a
                  else
                    0x2a004443d03681436a91837080816851cc7998d34a45a95c771651e0e95c320071a78551c26a55450406106851c75336195f86774c92589b7d909639b6510814421c629742270d2113e0a8274906632380e9903974887104077159cf5045617a84122c71854dc8d88943958c42a5a6759f24f35d8056276200cf78e19a985
                else
                  if c < 3 then
                    0x297d26db2a17e0026a89a822e9699a8154261b19c1d02e48e579564875982aaa728791f82120568859e26848b4237d62d24267e130c6904867580154409476919e36604012d5aa02c32202e124831618f0685a40897c13804941cd04d7d97221521939d685f2937e965c98c98584608c89e1e188d4a77a664e2d73591dd0a6
                  else
                    0x120086e78da62740460b25d01b0d3758a57923a0901c78b2681d771ca9d88866798f32429e6e43e891339804f54672a5a46de6e87693df24664e1d035410ea1608e848a924436125c16202e22422a71db9e98e110775b12679ea8389d0c95a25d016898b39b84a75552861a4e931930736439d6546e68879131d99e7a9b684
              else
                if c < 1 then
                  0x100c051a82090b2e2657a0a78f95f9d42ea84a31791e0d68668dd7c905998d3961c576421d70b744a5405e8878251e90ca24c9096129a226015aa603a8647a8ea932cc5df51e14d2142952da8934c3a2a1938100007ca62720878504815068b1a421430a2e28dd01e94102085c297263a013869d8a4982a2e80aa8dc15041c
                else
                  if c < 2 then
                    0xc0607cc3c800a4cd09f9956db8d06ce00760a3ca16300e58c09762555c3224d9703a4901a017a0ca5485600580f0a7a595092d78268e67e280c34595f9d60948c0558649560945824389a46a605136299e67c101948976a4c43673296c02892c598e30860e8572087c33572530635d02853092a275c5139546556978d5924
                  else
                    0xa05650d8039c62888d55063205a23ca3604644e26101948d79647034881dc18c5c20127ca9d121254855895b74da9a89a9226e40e932a381624a9a6145825df14b08a5d41c825874075e997899a2621c35708684389a3293cd98aa4a01f8e764e0a43d69c0a4d0c14627e625ba224e090108180572474d88f31655948da1a
            else
              if b < 7 then
                if c < 1 then
                  0x1e7535d800051791c2e848f81556865770b1e541165d81038e1048502918ea42aa542007049a9a66693424aaaa11601204aa020f80245e4a37068045469031c34c040334269414420245b2881e59cc88c42a081465a5101b04695118804e35a4cf8a044b10ca5d60d3e58d91a156500c016a4f3e821b7128d521798a1a821b
                else
                  0x479d5c2366a628999512c82a316a811658a893824ea996708a534614972cfa9300658305854c69e05b35009709e1de4037831d07aa4c45a26d79908652aa65431e04c81f8d61e7980419414067a199a88205525d008f9d821c5079e7a8f3e146574f29c0aaa985483d78a71c83582d46019e556a29742919814600d70d95e
              else
                0x275a28896a54100135917c2241212a9d62a2022dd12988c39a3a68a0106610690aa96ce54c79b25660985d8515678494060e96036e94d30894e449f11c7292db6d97df28d8c36108127e430f5e29278662de14385790c1a361ea4098f1c15d31273d275c7a391569618d58b29a1a0a0685029e04f29b3514c56109e005988a
        else
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x47d378516a1843d84287cf3668c279085634211d8a46e2755a8952395d5054ea86765135675da9669612545b91339828352755e10f1de79e4032a284614861435518aa119ca267744284a252d929466365c55522a72978f89e8936953956493e99067a526a3e361170190c2e67aa728a62a435c580b05b85848615454084d
                else
                  if c < 2 then
                    0x202412e99cf9e344c52505f30a98925a3e29141143e48091a905ba0d7990680065624233030d221d216a029163467ca0e51412cf0234a96852932d36539452271c41464e89e86049ca2513979c156849c50261e9574845d014219424e7e23d06123e03dd8aa0dc308464a157298c46d51c87c19203074d544c9d17c70a8227
                  else
                    0x1e6e61cd1d845caa32226c51259291203a33273c96d32e56004910596d280870a1e98a8226a8605c46406a30c84039b7e321c0d08c350136341fa9f9654916599091e57426227877642834e700584625f58680aa1d7557894497e730c3496085c27e56888939474dd15111265748d3617c988e61931f48258ea19a11985581
              else
                if c < 5 then
                  if c < 4 then
                    0x1098aaa36573583065865d02418091c504034a51a58d6219268417ca38104f9216df6207d414f6926d96002084e56226a524132a25f00565f3e30179497e42881dd1e89859605e678da42a605569d77076de9c4454a998598cf4d63aa59e84364230a36475c7811672d49224a3288692a094ce69799ca8499c8c8813a02a9e
                  else
                    0x2642651160b6d534d5018949d61107a705da683494494275252816437519d98405152137635056d95680d03e855b0cf94d79b9a53e428a9d931718baa82da60644d85720a0aa15f9c871641b44934b51c31529d5a460a38285c99f663a4d1293056081d662469e9a284a2280651e595a2927a90944628c12c461b4203cb563
                else
                  if c < 6 then
                    0xb70b29f9912ea16a85179e6dc86009e8cf0ce1182d538c52741085930b18b2a369baa341854b0a0682163358a5945f2c32dc4c32201d90e468e14f5417063dc7a53cb2e439b05064b06a6c822650184374f4a182444d4243000a466218805a01b0eaa951502e32094614995d94e529f76789419f6c18e022aa18292288311
                  else
                    0x14dc38341a01145f1aa91f4c27e18c824d8c898e39504f413298a1e7854891e3a661431d79c964e48444a4a970219a5ce60669f00a20990351a5017561620c85892aa4a055a8502d21134641249642622a904d1591964153460c275384f9d4a875023c801999b8e30123a500610599a21c0a20506948893d765d7061e69ca
            else
              if b < 2 then
                if c < 3 then
                  if c < 1 then
                    0x1c79334128d64d1a7a202e49d8715251a069838d03818c784a45d1600a31c95883922e146965b6a380890864390589f2c41aa1203807472c379650ca11a8918c8e59e805701da495267800656e9a8e3aaa5a3833053621da58f7d39101d900d7011c12c72a125605b5227aa0dc1930d206349e54c1c89654ea3d610a3cf108
                  else
                    if c < 2 then
                      0x1625594c2da00d42425475f6ca1284c73a86cd6dc15e15e0097a24191408577e499448576722270fa5c7026d594d6957682933c05a68873c1051899954297492a851563e488a1c27074cf75a65f6a12cc89f9c444244931a8933231057d9769a5a0507098934883dea622897e54033dd0052116db11486a20b6cb4608a49a7
                    else
                      0x840e88876164a09b74a1d918a58000d8947a45a38280065c39609dc95786464072328a85735365d46a4da71179750c99d8cd11801585300c55a36918f51689a22460c50448899259775401f6c93650c10e89db98758e0d38e4419aa7a4da840503c271398048662294e48606a15c39c8841818dc7918c676980b6d8591442
                else
                  if c < 4 then
                    0xc9073851a260a9cc15872a2663943c811b5813249d901e2877132570158cf2a30653148d22a67e90de7043888d8a9fa5f74e28359f0e950c59c55d94d49f01c445a971c67840a09280613272d068a5c9a4b10664589f9957949d36c294c1963a350a6850875d00e34a889d9d389d519a0e7c779b7488d228f85a0a805c1da
                  else
                    if c < 5 then
                      0x1e1281034e1020817604a085a63224a4252a0e3d99879241d068821054f09146a69e0231a32236d35e445b7a4a8921fa4220370320a15692a1d64859ea3554286a035a1499407432521506d70593d221fa0589445031b956a9a8497c39d89c34443930d91277c47074585d14e8a461d80d27a048e7401e9310a661d67c351a
                    else
                      0x217c19c116531598f25438770801d303545509361840aa43df7c10950c7356720918860103927aa549218d5564a3a198a591da4b1183cf9512d868716aa8a417308a826d154a3a76cf0571e299764e40168b8257407245da227791551199029a4270986732985d0016687d68809084004965557048e61e214a4a829da9a16a
              else
                if c < 2 then
                  if c < 1 then
                    0x1b4d150f5c635d8469182420a60862cb11118525a4eaa8c3976cf5aa2d88df44581e9445958880c716075e44f7d99a7497a0238414b31f52171682434a766a8f8c05c9a4a76226072862725e698121a5a8cda246e318e0917e8a270816d7026493a8658408d2201139250804a20e77958835147428c97a729830205f445767
                  else
                    0x111d82657532dc60e66a2866cb21faa168690e29ba54289a987972cfaa12478191139615433a436365760704c098746001817067a985e630fa9e9dd84c6575d689e85b185a892e62c9065a4d55d1953cb618364359aa61860130275894224470940173c4820067a01a218c41924c30d38213894cb1e09918286599e9158307
                else
                  if c < 3 then
                    0x61c06a50370415d04e71e04e68354740045c24f05a94c51578c3c01084158e5a5e15e75581e7092c716525684901455311408f166a441c950940c9d138a66894290c8e75114662c57cc106405a4b9c7451611168857324809006286a689c72e12ce452a1a06521910800ca0e8978000aaa872402c545454a347513063994
                  else
                    if c < 4 then
                      0x2891570f0d929a6192136172e465740c894a0e9271d12400c17934c394a05a1e72e09d668e10330b5061215101214aa0a74e465a6e76a1a8fa8888679fa810a65531ce80b6d342884f15e38380619566782460a41f18118d02991459a4950971100db61e5a110fa2a1e92532150e8a9a5ce6de003a0858b62926439796646a
                    else
                      0x1e5a3354a4298e72a6d855f20409838d7c196710a8111521174c772628c0d79d34583c300036a45d2d96409164dda2434798a8185d53d50524e491204b7e86049d794530ca1f3614230e692710d2000d882276aa463aa6c5386a9f8838876cb403128417488a8c9de3542c94563909e530651d44302026224299991338a203
          else
            if b < 5 then
              if b < 4 then
                if c < 2 then
                  if c < 1 then
                    0x281d39e205418e1116923d2992884899a0e950029a015c21d41055942c285a84460f41a5cf4649cb7812daa270c87639d1a0d60d91a6d95a50135c555b2d308c19e6c89e715e58735f6aa4045e79a462055a10ca651c21cd61d4c101b12a1ce10208d64d0d742536401d31881ba498df99879a744626aa841f5ca41312412a
                  else
                    0x1975d3285526009614c2a8d0283a31d78089c2912016919a0904c31136272321b5aa02786774286644b79d40471198e91509221e04f4a054031e75b94ba12795868a4048d20e6de38a6061e96ce81a4667cd81a2067ce001a033cd8d5102a988224c96009e686669e8478051a04644586678054a05d32893993617922ea153
                else
                  if c < 3 then
                    0x257e7194900691a65099027a575278cd89b58d75d29c520462220285a894609899625d60aa2949254989664142979e351f5643045841405ce4920183000851631962563564cd44115f922a9e2c39db08211b24e3d6a554176833917a1a407992ce30978436a2e368024331d7dc7d726775b3d6918789a8689d488109156812
                  else
                    0x1a15e10704d12900baa36875e552a3a35cc551209522a4661f71c59281246269748f10b5809846843965e07a95da6cc2c794a124000522366a547822950d28c93e874c60b19720769529209c20206135a6991d190b15512a654647422a6975c2969ce51f7845d18d508d509a497170e6aa2a5c71088d70b86908294a1491c2
              else
                if c < 1 then
                  0x289159cb20f9aa4e24c92814cb4992d631959a04a8e59494548da66925729b41025f1dc99b954627a4540d860a498a1598a1f6238413a70185e39204cf79d8ca0a64da0144c725f39322769219f147320a1a28939d49d74e40516591b82305e8de7e41228694085d63192d496838920a3933cb1198690ce9109a39527048df
                else
                  if c < 2 then
                    0x2571f60134e2488a98d808445238f3087c10cca249e5a4c51014f8015cc70e9ce61d70190ba5500d21938d6160a995b28e028a5411c3a638d4e31e11d15509830503073c06c93e629c00d62285415f85c44e9530d78416e571a11d748a271c10e0345221592a8c2de95d39c59659034241b04a75e5a42e220690248990871a
                  else
                    0x222d49a065e701763a880a30a629526785321096290a0548209453da2956588e38c121005d5a048a0d06a32626d146515b3d056540d08a79b7864e3a852560da65576395c38a5935819e216484c70fa985e18a33451dd69600b8c1a2364aa9f459308548a611cf8090846d39d56e335705d8528240d70cc2565c521d46284d
            else
              if b < 6 then
                if c < 1 then
                  0x285e00aa44b1298a31d9a582dc4c24897439177652879ce6e6a4c3a16d29471dc54e7884e041e1c585f0a05a78a14db50eaa31e38cc8463646962dd28858a4812574468a214705f3dc80a0e0a2260062a20f91a11429b51291d9591dc1dba0750b9866266e034788391768470280b0cc98884f11e64075d09281a1a8198413
                else
                  0x500f18921d60b7010d84d200195906634611e4c46c14296508e074e9a060a3d3a1a38ea9d4154e45619da9030829c99d85c11e44d21518253de2d484a3652474cc79e58960c5156d791d4045195a2a0860071a9a518f9df9dd9432c261e0161e62d820c640109a5e14460179448d0a448539c614495a548d860a3cb21f598
              else
                0xb15b6c8953187a011233aa8a014951f3239d478772189d1ca80a6499c01e3841991aa48276170060ce1e0387a6a5c602915d70c6c97890df14f3528506c34a694349939865c590a111a24d4956a868051535ca76355850d15c45b19772a81f118a835674d50909818441aa1dd4c492989fa1e48ca180c7aa198b802aaa3c2
  else
    if a < 16 then
      if a < 14 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0x1988b00034f2871111105a85175815863d946985420919b61092976000e7667d24857c298e4e34069251138d10152a608c44788b9a14027427c255079715f5608834a22d8aa65c23453d70c19571a50666105884c608e84a1d04999422132e97290442cc54690a28491f15c0258d100e11b5de60b8021866cf3a74644ea626
              else
                if c < 2 then
                  0x735d4c35a181078f5e62dc72720346561945299075259159015089b052aa931e74638a1634d30d24c549a28e368695563a24a4198a410a073838e111e6213235829d63a9312a1051a4d225904e91b51851379b58181101079154649e19e1c28d78cc84b64c6688a559544028925258e2145d784f189a9b9cf20a88955b75e
                else
                  0x228c35e29449848e1128266a5caa7041a689de90919c8088614a49dc186a4304280958960a3cba9d3aa3863e284d7d362a9cb14e5859519cb8dd10870d14450f4a325622135559d30c0d24264498e57e18e88120e40818067dd7880c471d15ba4c1849120de2589a43a088890a5a869420a7450d2182a82517082943001099
            else
              if c < 4 then
                0x196a77920111948ca68c8dd44338f91c3476c274e1e480a5023cb71814e32579978044d51a287507a516cf9488c980879b68b6586d80cc2621560c132441d70e30f64b4069e639d55c6631c826516974e3a309b3c498f1e609f25a48334f81b8531d594d3c446170818684520f055a5a0d26cb9619a058caa39cc895720395
              else
                if c < 5 then
                  0x245ba1804f14a26a74c8217cd70180d00316270a8617443c36df9c65a445248a45da239e38c260b595042528584384a015e584a6c040a9d64e21264280e63925e028176a35620c8cc5d40d06dd60070371a9de48d813a1a9cd34c08a14e2c21528c778738d4e72e41199c911710176489368d3566963128e05a589709b396
                else
                  0x64411a19ca3d85859698a76858d99605dca4749391926270ea97354a634e31ce55d661a6249608a4821a16130cc7068148d988e9147d06837810a471a4dea197106d78884a81298c088290c5958da29ea4f99f21a44824c2007072d28c30d90d870e0413d1a181109671266cb2d031208f3d34299c9a5e4e78a7022687897
          else
            if b < 2 then
              if c < 2 then
                if c < 1 then
                  0x5a6185b9df91f8d976694ba092501182a191e54480751b9a15129cba568e831fa0254a5031214612ea9486e91c880d19e81c6076471cc8121c918335e8c74471de4665425c94486009a138a11c1db71fa940826a7791a9e6970d941e5860e9a257cb159506a0c2e602584a85054599e05829571320f2052cd3c025a5ca3c1
                else
                  0x64a33d39d0618096a6865574ca2675f68d98c151a5871f1d32894943ea3906ce4c73646270c820a3981d21612876de72845c11e7dca0548e7960629cb19444b3853078c615da9820388f7452405ea15fa299574d47402d21296a32c878f8228860d99c34dd4a36221808002657109823a61e541f42080e79059d75b924765
              else
                if c < 3 then
                  0x361781605a71b1436df3847412171df9064116250097113617d7501a8f1545268677db5c41c129d7d46482ce5a16004c414a2594216174645259cba246cf3a989c8428257c26d11445ce34284939471b1511d22017c8a665847421cb1d34ea99b7cd1a58252576a915980e7a15d36a60435c47212e74df7c346a1a45da119
                else
                  if c < 4 then
                    0x81568a135ca8a80834a50a7c594c1e6a9a99759f72244f6645cd4583901e695272324964641a3543dd00a62918295d2676648113917281e7822648280040405a9549e6577e6a8836399710d21b890a040e826298d2a11c998616079682929e65c1574450156c76e8a872595862a69d165f50f8605a6a179d90c83a9197667
                  else
                    0x224e8285554a22a4889801558c68594ca4a7a57919410d24119491193522567c80a21077db22a9c72e84ca72008069b3016577203e238522589a9d288d1c920a55ea4f4c260159f12081448e81aa9f8a12a43242100dc31771598708b2216df25781746144e08e6cba5caa97c119da613a08060d5348912a49984425219646
            else
              if c < 2 then
                if c < 1 then
                  0x1764b7555e63112103de5829855104686e695015e44118459c3476882e37dc70055c94319801034299e643400a86518a6790e3ca8cc3d30d60156996254601a129d44430502540301f4dd3698027014e13cc60724534c858655093486a963dda95567a878cd7a655e08e4473c4a083a87229550151e774119b39c3e88881de
                else
                  0x62a0531e64591284f783a834e480d6405aa9c92cd6db7c846212678e9c25179162c6048a5d3249a43cca9c50f1297994280516cd4c5a462cc48ea4d35179c2616cd45b7e46064492e86156181e06db90f6103e708b25c05b6859cb92984b7149159180862e26508e67d96e595549d84e4e18800d37074443516a706591f
              else
                if c < 3 then
                  0x279ce40e6120609650a244a29f11e7cba2318e1200d08113cb890149289a638927e31cc383a4f80c4d360f5562139cf8a121935c94ca646c54c3881a491ea58506a394292a464a69c4463651a8f94611d4aa55e5c214385536188f481a811208d49119a076278505e7d5a9099f6413c15d09653508d539f2e9a510da3913c9
                else
                  0x154904aa5dc2d736604474484b9cf55a44e00449e01a09e4a49631137de24b39da4d2d69d71e055f2cc8432ce44245379849f2a40038daa4396285352800a1612869197e2a6a89975a12444d2604245c92d98c139899e9c23d06643630a71c29dd984a22748a811432277aa30c1a398125a9c882a14216070a2428862e4215
        else
          if b < 4 then
            if c < 1 then
              0xa20894810990711d6813200e115848a89e7004a224b24f09712522a1c40875038e57c524015b7951549dc1859a35a16d3a5978a40f1529dc4ea565a0b24268d5083e1886a01a919a7983a122076cb9171a498e857364425a427ce9501038111504cd42a9df3821444c860901f30a8478e892748b39c4c6a8702441a9a799c
            else
              if c < 2 then
                0x292649692675baa129204c9cf4cf5d3951a0141811770e19d7945d475b0906d025c1dd84436a10210009378b2261dd5579db8c72218982492dd0042435de88e0cb0914d91e5a563536e36d9594a575926970c86545403e935f3c216931c9d044b30824611e3d25a670d9c395779098618701ea893cea8f70e8e199740ca15
              else
                0x106812e5a19a285247e19880d32056403ce9aa2d306470b2072c60c63164569d12025169db6d06035a00e044b18488f15e25e8c38a33460d08615620657653994930292237db96422988d0505034064d155c4446018c23122161c27440e882a0cb35f45d7a44dc3c80dd0295819828623cd85f7550dd344680195a4e3d5809
          else
            if b < 5 then
              if c < 1 then
                0x1f7268837e221645e12a881aa77046c4927017a94a994939965ea61f2432e871f48c41e1a848a64e31a1c22a37633ea2033068115e145188a41b79e4db01c12558819122701991750706321038d22376a3e30ca85d8899c532608f7094cd46a2263a712a8aa44a11572a75a99b7613d49c839512a40766765d0a161d8228d3
              else
                0x759f10e80c9124df0d1a9ea0720d2512007545065d28043097e5a4b4c98431e418448a06854408772245409691c58191508a2877589cf8de8e6a418a2983a8719d6466086252daa5632a0851a811261c348a6a0aa0ce4c72436a880689119b8a090da239a3a9e72274f8a288120a8121e012559e11c78c7a09572c3316903
            else
              0x1714d58e65e6d56116411612c5a015c435361a7968898464a73e215a0d88c831079a41759d6505567a561774e38d9430860c239ca9f3c98d821e6e929698a0c589d55684b8cc2602a34643441c32406c698c6601513133469231632510687a4a591e335f75b6c42585517a4a9f5230887220253d7783a6798f2131d4085180
      else
        if a < 15 then
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x199d24818d11d61ea74a4ce51d108a4320d5480d34263a30c09d534baa83033432d399f9a06504ea9183480947e978b4d44aa342602a060e691855426785f2e510134a6a294619152904ea6032a36704646899b2992661531e298716034635086910631e4c0a26054a40a5044c7818cc8840999589175d94e68cd1691c9866
                else
                  0x1d79a449a132002415202267858c644e1db21901525420960f36a0cd9ce26655c65f21b15a6027d66cd6a12880c800451d7e8598764203a484c056a94d51a6a154a09734921a0699217444497895a36d96527d345f85e28ba802c21a129950b2819428667dc94d2908df00d1db29c46786661a0e545a1832c64409408d088f
              else
                if c < 3 then
                  0x1480d5c94936622c48019a515615e48b9027ca6e12938d2a6076485b3a01d25239e38930118dd1dea8ca415e801b28b4c57008e869339b1501189e48cd32065a14b6407d32161432847869854a34d168540f342a6410781779021514b2435856e88da80649f5e15dc58d3e01d105a3d17563148cb7817298047c22575c92e6
                else
                  if c < 4 then
                    0x1d0db15c64649d9269a15cf59009e89d8570981d44153e561d7195dc34020011a65278f2cb88f9628852ce66410f52578594ca020e90505dc6a74a09692c86561d710832142355328e31d4462a63e82c956071d7e631d28601a1e2583a5678355225d304242a07605a4d88c5887103447824826814e00863a119e35180c09e
                  else
                    0x9a44cd4215013a30a25d81a364b05632839c9089c87d10cc7c20c771690e0170a805381435b9939214229df80b71705301aa2191338b9934e73134e834a6141a01185e37980ea86490e65a1055426d79202c32047059aa1146896a478680940789a69178b7113531db36409c8229e004f2d86d37950e395b69d80d14d6d9
            else
              if c < 2 then
                if c < 1 then
                  0x1a6a531b35d8561038697657155c23563a116728f84da020a94d220d7d28981cc60a31d0a68648da3297854609030d96909a74cf7e130395945a06270065639b01930e5674cb7daa18a6332045a2501a8a123270ce0db31d4c801879b09034e9d92027499025c11d462694971c196a68a2668f5886e9291a5f85969c08c597
                else
                  0x27cb2c81958a281f3115e0a250c01897c47492d888c8575dc4408636a494184416710b3666921cb0228c69657a074e1a18c740e5850452407010674637854451cd1120457822c310019138c7e35d2611a911d619b8a7a964452671982565510a48c464f448110991a2005ea0805430110804160d55b5e311751029a1565a3
              else
                if c < 3 then
                  0x1d3a535e16980c69a19f0d05e06600ca0d985b8c45623458045136c34998981a2a0886559d70588d36aaa04a86661607df9e51138c418f85f7876dc35c6652c60d0a406d418c9538630280ea71c30395b35c3cc7a99d13d180a5a621f9864e7447a835cb3683133943d369f1e67c311288634b92671310489611c6405d18c2
                else
                  0x1708d6c68683c35ea81625a6cd20755b21a08c4e3a003d924d89c05d06a3294244e34850409c571810816764698725c08975541aaa380184541d52715346370170d64114599da842c95cf68d2a36071401e101b0112017c50cd01c18144da535274de51b107305046915a95769854a884198d590098928c1013531605a808b
          else
            if b < 3 then
              if c < 1 then
                0xe54145f62168331c3551830035e4a0355a11f4d25d70100219989554074e45977803cc7aa7223658d05571cda120da38660e75200179730631345674b9d73866d88072a29016ea70c6990425811115150607d55c8a6690f0df84a89e3044215510296156637a82058d180480e70d5c09172c72858c364430d45f7125dd729
              else
                if c < 2 then
                  0x321d8e1a8010250560148d39d3a19a26805682a23e109c6a04537df2609a75c3a9241361d2452c450311d1665937150a3aa160359b9230152da16709b44055e8c79592e806119c243a9a4db3625ca6cc3687861e098d44b35180b42648092125106859a3e19880845973e02588152aa9df0df4d662a79f354908260298424
                else
                  0x695e20680989b3ea0c10279da699269060aaa4599d70660e776a9a3a975a24aa26190b25319190f1991907013d16106ca14559379308f41065c5ce91b30601f8e50991517209846261db99e79a71c40ca169268602432c805f9df0d9947a2436815a68a7516dc98b20f294598a905432a28620941881177207a75d6495750
            else
              if b < 4 then
                if c < 1 then
                  0x1975614270f71611225d3228a83530aa04c1e604930d86166800185a3891e894a0161813865d22a530ca1c08f4e56023cc7530c092230b6422d0a816e579404015004c31b9465c34cb6982df9003891e805b2d4a593905de9519667e84538199667e709b41d0e399e16051c0c31a82569a6a1a7a911b49b3491c40e02153e0
                else
                  0x31c438a56924e19b61362a0018d12003c33649d83cb98ca842863908900cc3aa3c066a581a247e0780884a91a450d63c096959e2a892252a1aa5c5711aa6650a1c9880885c80536ca00ea05759784924a0788940f06a1c62c01635497894941d1109a5b59f81e099a506072238d43230da6cf0456a7aa316442219f48895f
              else
                0x8403729a098099d205291f2d67dd2cc99a6df1e63859296673aa951498a197d86918235548872c24586996187a409c80b28586354c54b2867281df7909654a53077666068ea6205203537985c90a335a9813158161630c54cb1449433486a900b51629684432375f11f68c3d02c81c654b3d83591e13a1759896625108123
        else
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x1471128720525825f1e7a406de4d63e43d105122a355a243d1824a0579f96a1875994e552365b7518e584320daa408f01764b2102264db4d07287cc3a90169cd4e40c524b94079ca9909a4121d91de7033517a94c02d2110a073e37030cb04f6da15479a10d74014c54e3236483a46c40df8cf7150c40ce4a41e82122c206a
                else
                  0x1a0a68921867a008d8e73db5cc369a8110a9530ca1d394c044a5931d90a79926771540844646082039441644f6406e4a5c488a492a944930d9606c05846d16ea66a85001645b00599f55699e0d58050294a380612990c3a68e5505a117068e32437446d84996d53c445a72a4c0a592499e08405035a5a259cf166355013269
              else
                if c < 3 then
                  0x2519e5a004f9156542869dd81f6cd69c9e646231f61b1c77534476911a86de50c98782484424a1894184891df8a648e4a3a59a82507169383561a935c87e21e011992254740ea99694a9938c6194e7a4b99a424109a4245a5a79d05a65978a569011a5cf80b19942428c6c04a3a2a992a8e6d655a6104592939885dd1e02a2
                else
                  0x1a1892c904e4029d37cc22362521c0807c05292c81aa0cf65851a1da55026869c4cf64220001d409a049d188366066746691c81c28d9808a59a15010519440208e998b58161190e50f9a245b4019a46d845378a3602835a92da02859e10e6695548c974020a7150963c18803202057a218c7585d748c4c44501e999080c82a
            else
              if c < 1 then
                0x4061a4c95848070b89a71c4657e5a090900623c0294a1d0977666ea5ea4e091b18614b46a1955e59c20589e185f18c18731aa1aa852dd35456a54ea41316511a9f2ce89c58f5c68911532a85448122909a26c39162041e37cc26a98c99f10c65f11b1567d575e712a9a765a572689dc45e26828b5e39c29e6a874203831e4
              else
                if c < 2 then
                  0x389f32a2e03415665e68c46580a74e33ea68a19f208097668946a5d7446052c14972821ea22a80480f113a0b0948e525c2ca85a8662456e77293821c63d0a0b7644699e29485c585934f48d2c454745e71661260a0922212c0321542650a057404a254e7a22003249d594a15060b9c795866571790f36a66930019438198a
                else
                  0x2a6c99d10a76ca96820c2d616a9ca7ea5cd1063221469c13d14d27db05801580c5296a5a8f09548d55b513a1d3c62931c80a675409b86a3d70252970e80c37909e095b9d845aa825544648cf751a0f1cd29664865f9a09662172532e34244c51cc9d591c80061e0a074e3560d756a98d10b3999099a90c78d6305a8f61f504
          else
            if b < 3 then
              if c < 1 then
                0x1d35e65e80945c65b38b8d42634ca6521d621d4428126c63e50539e666528d32825b824952785a997da95b1a87c68834ea79211f16962478b51910c8693aa79c0d37a778d6a811615f8e214364931f18868d0231d59e7a9e9463484e399225755424710a79a0c59112555692a83879c22122d3706a556e33a31266022a9847
              else
                0x248d76da5d88ca98f89e60971f342a0945e34964c36530558325a9a88e23a49546de1429923c281ea148d04cd7910a1248519a963dc7dd11169612034da421a550560d7142c3a4f8dda9399a08d4cd3958222173868a559f3e6a8f6e1a5e78e3dc4dc89158a308741361085545661743111a8c698822a4d82301696754f1e4
            else
              0x238c77d2254a8089d0052a49c26268c85472a81d72127e581fa491494608e94433c98df7e02e18c56224165866e17090687813921676cb26800898e42741998885d82376a25889465d42632554540d40c6287e10670c520f18311aa1b18700c55631e40118faa201d9164a4a4074ca1e9e091925471215b1ca98150a944952
    else
      if a < 17 then
        if b < 1 then
          if c < 1 then
            0x2aa93aa624429650e29a00f8c2a428cd15c69950782400a6dd9571aa7442505690958e12e42161c3a259625d59957a39d595e8593e972215a2cd9d52064288cc74450969b6061050cf60c4602844238553513d5a2541249f0db61ea9b95d5a88655c00181522488945e400708f54b7c91e521d5d31666202e945e20d290894
          else
            if c < 2 then
              0x2a95455235b156749510a4f48a5d27162d03979176120aa0977ce0d9954a1aa4764182075b3555dd58f8df04d0ea9803cc56aa228445dc9da1dc1005234972e39c0a248cb2251a714f6219982224a518c20160081264e6da0de097a67340204a0166741e81136741f6698693914e161b1120ce31f4c154ca1835d22281e8cc
            else
              0xaa26e6a285ea4686c121c15831c70a3e441b11034f89b1da44b80a3476e575c6906604024619da08d4df51a32276804f14728a998a9645426780a2855e15081e3a4f1103a22879de9ca6d13184134de8a815e71c98a5171e27586891cc2259946a47689917259910878126274c486131b1d91090dfa8a41e7220d58e05d6
        else
          if b < 2 then
            if c < 1 then
              0x490b2da89170f51b9e236940825b74080b8221ce7e84de68894c34a8df7a50d8623312aa540e75261f2ea067347a1d81571d2801948d100279c10720e0838d09cf4181d225c4e892a2661819a12408a686508f469a1b3e16cd0699e988948e4031a5a248508672e68a57c70c8a56a9a69e9a78d57265e66e22c4a8a00228c
            else
              0x160d7799a4d6de513a0b0a09995d72069e14a711985035004030b84b30826a6e596022509352901b99f1132967452ca9640018a58cfa97782329aa135e1a484439401659330f19c68849a3552e44a21cc1c66509a3aa84d316495c09f65b08d7e431c11c10f34d59b6900d818a9a38901936d649488991985a5aa5c6966128
          else
            0x23ea39f9628a33e79842db4195451d61e148d8d30a572a59d743a47a8d36952619201795f1679a2a857c581688690d7c31df4159e83c35a73c22c300f6cf32a80164f39089c6da683a516509534c66939c401b44a55e19c8976837526259615827e100508b2c099e5909e13d0050883762a5311da0291a9ea6978ca2ea4a1
      else
        if a < 18 then
          if b < 1 then
            if c < 1 then
              0x2434005648231c00b605424a801c736a21a254298a560df5027c32aa31300e9c4243585a4734b24794e5962a53ce3a222036300508f15728e452a608928814e86d81c3a8380ba41709a1a0ca20b6a0a940d314e628a475579e0a017886426504440de0cda4d68560b2a84826553d71dc0273053dc34d3d36954d690ea1a246
            else
              0x238e8014ca1086df09b221711aa675479c7910d019f6199cd8e696a5477e75cb80b5141864da3c234584d9217cfa6219d1870647018cf30274560f54211f30d1281a31298d15c640a24a55161930b88d7897693985c248c58f26751860c8242d79615e2aa3858567a0461335f4513053d48dd40565d3268270120cb36614e
          else
            0x227a391014d76965e54561105d593a954d261e2e5318a580ea7d92958cb38e7dd49e6a13a65e02e92cc6612c10517dc04d2088e67dda4c04474a2187a0a2a814a179541c9a968100d5897700522312a1428248110d68c42030f7c07a91c469e94552665ea615522164d55435e41220592d1069442a4b69d3874c40e53229e3
        else
          0x1461924e30724644d1627949819270891284890972246080e414b789965026a143a85d52191e19212627cb4c12551829182158887111911d389e39899f98d7699134a944d0545d0887a49a081480859a46aa3862642cf94a6d41c975fa1aa233a1654a644542857c89627809e42965461869c86dc9db79150684108ea072c1

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 5120)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2560)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1280)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 640)) &&& 0xffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff
  let x := (x ||| (x <<< 320)) &&& 0xffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff
  let x := (x ||| (x <<< 160)) &&& 0xffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff
  let x := (x ||| (x <<< 80)) &&& 0xfff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff
  let x := (x ||| (x <<< 40)) &&& 0x3f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 43 46 63 1099511627775 169 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 48 :=
  certifiedLie 43 46 63 1099511627775 169 pick data valid

#print axioms TasakaFour.Packed.N048.iso
end TasakaFour.Packed.N048
