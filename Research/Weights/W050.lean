import FourLieCertificate

/-! Kernel-checked witness for weight 50. -/
namespace TasakaFour.Packed.N050
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 19 :=
  if i < 96 then
    if i < 48 then
      if i < 24 then
        if i < 12 then
          if i < 6 then
            if i < 3 then
              if i < 1 then
                ⟨0,1,0,18,rfl⟩
              else
                if i < 2 then
                  ⟨0,1,1,17,rfl⟩
                else
                  ⟨0,1,2,16,rfl⟩
            else
              if i < 4 then
                ⟨0,1,3,15,rfl⟩
              else
                if i < 5 then
                  ⟨0,1,4,14,rfl⟩
                else
                  ⟨0,1,5,13,rfl⟩
          else
            if i < 9 then
              if i < 7 then
                ⟨0,1,6,12,rfl⟩
              else
                if i < 8 then
                  ⟨0,1,7,11,rfl⟩
                else
                  ⟨0,1,8,10,rfl⟩
            else
              if i < 10 then
                ⟨0,1,9,9,rfl⟩
              else
                if i < 11 then
                  ⟨0,1,10,8,rfl⟩
                else
                  ⟨0,1,11,7,rfl⟩
        else
          if i < 18 then
            if i < 15 then
              if i < 13 then
                ⟨0,1,12,6,rfl⟩
              else
                if i < 14 then
                  ⟨0,1,13,5,rfl⟩
                else
                  ⟨0,1,14,4,rfl⟩
            else
              if i < 16 then
                ⟨0,1,15,3,rfl⟩
              else
                if i < 17 then
                  ⟨0,2,0,17,rfl⟩
                else
                  ⟨0,2,1,16,rfl⟩
          else
            if i < 21 then
              if i < 19 then
                ⟨0,2,2,15,rfl⟩
              else
                if i < 20 then
                  ⟨0,2,3,14,rfl⟩
                else
                  ⟨0,2,4,13,rfl⟩
            else
              if i < 22 then
                ⟨0,2,5,12,rfl⟩
              else
                if i < 23 then
                  ⟨0,2,6,11,rfl⟩
                else
                  ⟨0,2,7,10,rfl⟩
      else
        if i < 36 then
          if i < 30 then
            if i < 27 then
              if i < 25 then
                ⟨0,2,8,9,rfl⟩
              else
                if i < 26 then
                  ⟨0,2,9,8,rfl⟩
                else
                  ⟨0,2,10,7,rfl⟩
            else
              if i < 28 then
                ⟨0,2,11,6,rfl⟩
              else
                if i < 29 then
                  ⟨0,2,12,5,rfl⟩
                else
                  ⟨0,2,13,4,rfl⟩
          else
            if i < 33 then
              if i < 31 then
                ⟨0,2,14,3,rfl⟩
              else
                if i < 32 then
                  ⟨0,3,1,15,rfl⟩
                else
                  ⟨0,3,2,14,rfl⟩
            else
              if i < 34 then
                ⟨0,3,3,13,rfl⟩
              else
                if i < 35 then
                  ⟨0,3,4,12,rfl⟩
                else
                  ⟨0,3,5,11,rfl⟩
        else
          if i < 42 then
            if i < 39 then
              if i < 37 then
                ⟨0,3,6,10,rfl⟩
              else
                if i < 38 then
                  ⟨0,3,7,9,rfl⟩
                else
                  ⟨0,3,8,8,rfl⟩
            else
              if i < 40 then
                ⟨0,3,9,7,rfl⟩
              else
                if i < 41 then
                  ⟨0,3,10,6,rfl⟩
                else
                  ⟨0,3,11,5,rfl⟩
          else
            if i < 45 then
              if i < 43 then
                ⟨0,3,12,4,rfl⟩
              else
                if i < 44 then
                  ⟨0,3,13,3,rfl⟩
                else
                  ⟨0,3,14,2,rfl⟩
            else
              if i < 46 then
                ⟨0,4,0,15,rfl⟩
              else
                if i < 47 then
                  ⟨0,4,1,14,rfl⟩
                else
                  ⟨0,4,2,13,rfl⟩
    else
      if i < 72 then
        if i < 60 then
          if i < 54 then
            if i < 51 then
              if i < 49 then
                ⟨0,4,3,12,rfl⟩
              else
                if i < 50 then
                  ⟨0,4,4,11,rfl⟩
                else
                  ⟨0,4,5,10,rfl⟩
            else
              if i < 52 then
                ⟨0,4,6,9,rfl⟩
              else
                if i < 53 then
                  ⟨0,4,7,8,rfl⟩
                else
                  ⟨0,4,8,7,rfl⟩
          else
            if i < 57 then
              if i < 55 then
                ⟨0,4,9,6,rfl⟩
              else
                if i < 56 then
                  ⟨0,4,10,5,rfl⟩
                else
                  ⟨0,4,11,4,rfl⟩
            else
              if i < 58 then
                ⟨0,4,12,3,rfl⟩
              else
                if i < 59 then
                  ⟨0,5,1,13,rfl⟩
                else
                  ⟨0,5,2,12,rfl⟩
        else
          if i < 66 then
            if i < 63 then
              if i < 61 then
                ⟨0,5,3,11,rfl⟩
              else
                if i < 62 then
                  ⟨0,5,4,10,rfl⟩
                else
                  ⟨0,5,5,9,rfl⟩
            else
              if i < 64 then
                ⟨0,5,6,8,rfl⟩
              else
                if i < 65 then
                  ⟨0,5,7,7,rfl⟩
                else
                  ⟨0,5,8,6,rfl⟩
          else
            if i < 69 then
              if i < 67 then
                ⟨0,5,9,5,rfl⟩
              else
                if i < 68 then
                  ⟨0,5,10,4,rfl⟩
                else
                  ⟨0,5,11,3,rfl⟩
            else
              if i < 70 then
                ⟨0,5,12,2,rfl⟩
              else
                if i < 71 then
                  ⟨0,6,1,12,rfl⟩
                else
                  ⟨0,6,2,11,rfl⟩
      else
        if i < 84 then
          if i < 78 then
            if i < 75 then
              if i < 73 then
                ⟨0,6,3,10,rfl⟩
              else
                if i < 74 then
                  ⟨0,6,4,9,rfl⟩
                else
                  ⟨0,6,5,8,rfl⟩
            else
              if i < 76 then
                ⟨0,6,6,7,rfl⟩
              else
                if i < 77 then
                  ⟨0,6,7,6,rfl⟩
                else
                  ⟨0,6,8,5,rfl⟩
          else
            if i < 81 then
              if i < 79 then
                ⟨0,6,9,4,rfl⟩
              else
                if i < 80 then
                  ⟨0,6,10,3,rfl⟩
                else
                  ⟨0,6,11,2,rfl⟩
            else
              if i < 82 then
                ⟨0,7,1,11,rfl⟩
              else
                if i < 83 then
                  ⟨0,7,2,10,rfl⟩
                else
                  ⟨0,7,3,9,rfl⟩
        else
          if i < 90 then
            if i < 87 then
              if i < 85 then
                ⟨0,7,4,8,rfl⟩
              else
                if i < 86 then
                  ⟨0,7,5,7,rfl⟩
                else
                  ⟨0,7,6,6,rfl⟩
            else
              if i < 88 then
                ⟨0,7,7,5,rfl⟩
              else
                if i < 89 then
                  ⟨0,7,8,4,rfl⟩
                else
                  ⟨0,7,9,3,rfl⟩
          else
            if i < 93 then
              if i < 91 then
                ⟨0,7,10,2,rfl⟩
              else
                if i < 92 then
                  ⟨0,8,2,9,rfl⟩
                else
                  ⟨0,8,3,8,rfl⟩
            else
              if i < 94 then
                ⟨0,8,4,7,rfl⟩
              else
                if i < 95 then
                  ⟨0,8,5,6,rfl⟩
                else
                  ⟨0,8,6,5,rfl⟩
  else
    if i < 144 then
      if i < 120 then
        if i < 108 then
          if i < 102 then
            if i < 99 then
              if i < 97 then
                ⟨0,8,7,4,rfl⟩
              else
                if i < 98 then
                  ⟨0,8,8,3,rfl⟩
                else
                  ⟨0,8,9,2,rfl⟩
            else
              if i < 100 then
                ⟨0,9,2,8,rfl⟩
              else
                if i < 101 then
                  ⟨0,9,3,7,rfl⟩
                else
                  ⟨0,9,4,6,rfl⟩
          else
            if i < 105 then
              if i < 103 then
                ⟨0,9,5,5,rfl⟩
              else
                if i < 104 then
                  ⟨0,9,6,4,rfl⟩
                else
                  ⟨0,9,7,3,rfl⟩
            else
              if i < 106 then
                ⟨0,9,8,2,rfl⟩
              else
                if i < 107 then
                  ⟨0,9,10,0,rfl⟩
                else
                  ⟨0,10,0,9,rfl⟩
        else
          if i < 114 then
            if i < 111 then
              if i < 109 then
                ⟨0,10,2,7,rfl⟩
              else
                if i < 110 then
                  ⟨0,10,3,6,rfl⟩
                else
                  ⟨0,10,4,5,rfl⟩
            else
              if i < 112 then
                ⟨0,10,5,4,rfl⟩
              else
                if i < 113 then
                  ⟨0,10,6,3,rfl⟩
                else
                  ⟨0,11,2,6,rfl⟩
          else
            if i < 117 then
              if i < 115 then
                ⟨0,11,3,5,rfl⟩
              else
                if i < 116 then
                  ⟨0,11,4,4,rfl⟩
                else
                  ⟨0,11,5,3,rfl⟩
            else
              if i < 118 then
                ⟨0,11,6,2,rfl⟩
              else
                if i < 119 then
                  ⟨0,12,2,5,rfl⟩
                else
                  ⟨0,12,3,4,rfl⟩
      else
        if i < 132 then
          if i < 126 then
            if i < 123 then
              if i < 121 then
                ⟨0,12,4,3,rfl⟩
              else
                if i < 122 then
                  ⟨0,12,5,2,rfl⟩
                else
                  ⟨0,13,3,3,rfl⟩
            else
              if i < 124 then
                ⟨0,13,4,2,rfl⟩
              else
                if i < 125 then
                  ⟨1,3,1,14,rfl⟩
                else
                  ⟨1,3,2,13,rfl⟩
          else
            if i < 129 then
              if i < 127 then
                ⟨1,3,3,12,rfl⟩
              else
                if i < 128 then
                  ⟨1,3,4,11,rfl⟩
                else
                  ⟨1,3,5,10,rfl⟩
            else
              if i < 130 then
                ⟨1,3,6,9,rfl⟩
              else
                if i < 131 then
                  ⟨1,3,7,8,rfl⟩
                else
                  ⟨1,3,8,7,rfl⟩
        else
          if i < 138 then
            if i < 135 then
              if i < 133 then
                ⟨1,3,9,6,rfl⟩
              else
                if i < 134 then
                  ⟨1,3,10,5,rfl⟩
                else
                  ⟨1,3,11,4,rfl⟩
            else
              if i < 136 then
                ⟨1,4,2,12,rfl⟩
              else
                if i < 137 then
                  ⟨1,4,3,11,rfl⟩
                else
                  ⟨1,4,4,10,rfl⟩
          else
            if i < 141 then
              if i < 139 then
                ⟨1,4,5,9,rfl⟩
              else
                if i < 140 then
                  ⟨1,4,6,8,rfl⟩
                else
                  ⟨1,4,7,7,rfl⟩
            else
              if i < 142 then
                ⟨1,4,8,6,rfl⟩
              else
                if i < 143 then
                  ⟨1,4,9,5,rfl⟩
                else
                  ⟨1,4,10,4,rfl⟩
    else
      if i < 168 then
        if i < 156 then
          if i < 150 then
            if i < 147 then
              if i < 145 then
                ⟨1,4,11,3,rfl⟩
              else
                if i < 146 then
                  ⟨1,5,2,11,rfl⟩
                else
                  ⟨1,5,3,10,rfl⟩
            else
              if i < 148 then
                ⟨1,5,4,9,rfl⟩
              else
                if i < 149 then
                  ⟨1,5,5,8,rfl⟩
                else
                  ⟨1,5,6,7,rfl⟩
          else
            if i < 153 then
              if i < 151 then
                ⟨1,5,7,6,rfl⟩
              else
                if i < 152 then
                  ⟨1,5,8,5,rfl⟩
                else
                  ⟨1,5,9,4,rfl⟩
            else
              if i < 154 then
                ⟨1,5,10,3,rfl⟩
              else
                if i < 155 then
                  ⟨1,6,2,10,rfl⟩
                else
                  ⟨1,6,3,9,rfl⟩
        else
          if i < 162 then
            if i < 159 then
              if i < 157 then
                ⟨1,6,4,8,rfl⟩
              else
                if i < 158 then
                  ⟨1,6,5,7,rfl⟩
                else
                  ⟨1,6,6,6,rfl⟩
            else
              if i < 160 then
                ⟨1,6,7,5,rfl⟩
              else
                if i < 161 then
                  ⟨1,6,8,4,rfl⟩
                else
                  ⟨1,6,9,3,rfl⟩
          else
            if i < 165 then
              if i < 163 then
                ⟨1,7,3,8,rfl⟩
              else
                if i < 164 then
                  ⟨1,7,4,7,rfl⟩
                else
                  ⟨1,7,5,6,rfl⟩
            else
              if i < 166 then
                ⟨1,7,6,5,rfl⟩
              else
                if i < 167 then
                  ⟨1,7,7,4,rfl⟩
                else
                  ⟨1,7,8,3,rfl⟩
      else
        if i < 180 then
          if i < 174 then
            if i < 171 then
              if i < 169 then
                ⟨1,8,2,8,rfl⟩
              else
                if i < 170 then
                  ⟨1,8,3,7,rfl⟩
                else
                  ⟨1,8,4,6,rfl⟩
            else
              if i < 172 then
                ⟨1,8,5,5,rfl⟩
              else
                if i < 173 then
                  ⟨1,8,6,4,rfl⟩
                else
                  ⟨1,8,7,3,rfl⟩
          else
            if i < 177 then
              if i < 175 then
                ⟨1,8,8,2,rfl⟩
              else
                if i < 176 then
                  ⟨1,9,3,6,rfl⟩
                else
                  ⟨1,9,4,5,rfl⟩
            else
              if i < 178 then
                ⟨1,9,5,4,rfl⟩
              else
                if i < 179 then
                  ⟨1,10,3,5,rfl⟩
                else
                  ⟨1,10,4,4,rfl⟩
        else
          if i < 186 then
            if i < 183 then
              if i < 181 then
                ⟨1,10,5,3,rfl⟩
              else
                if i < 182 then
                  ⟨2,5,3,9,rfl⟩
                else
                  ⟨2,5,4,8,rfl⟩
            else
              if i < 184 then
                ⟨2,5,5,7,rfl⟩
              else
                if i < 185 then
                  ⟨2,5,6,6,rfl⟩
                else
                  ⟨2,5,7,5,rfl⟩
          else
            if i < 189 then
              if i < 187 then
                ⟨2,5,8,4,rfl⟩
              else
                if i < 188 then
                  ⟨2,6,4,7,rfl⟩
                else
                  ⟨2,6,5,6,rfl⟩
            else
              if i < 191 then
                if i < 190 then
                  ⟨2,6,6,5,rfl⟩
                else
                  ⟨2,6,7,4,rfl⟩
              else
                if i < 192 then
                  ⟨2,7,4,6,rfl⟩
                else
                  ⟨2,7,6,4,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 14 then
    if a < 11 then
      if a < 10 then
        0x0
      else
        if b < 5 then
          if b < 3 then
            if b < 1 then
              if c < 9 then
                0x0
              else
                0x1d00000000000000000000000000000000000200000000000001f0000000000000005c000000000000001400000000000000000000c000000000000000000a40000000000000000000000000000000000
            else
              0x0
          else
            if b < 4 then
              if c < 3 then
                if c < 1 then
                  0x0
                else
                  if c < 2 then
                    0x175e8054123816791a033190c535b3d14113c198085c5602ca2261521dd6db62765e34c92a68d7c91490967049e220fa200dd25410e90a74062641b8d90546157802650e530d24e3099298836004944d891a3e49dea4a9df75069a059011589746a66a5a0947083059027e09cd4c06e87992d23e989d5c33417d701216555c0134149d1255a916d7a966833e07cb31ea9f
                  else
                    0x1d6063d02085685468241e930d625a4216394faa31552d68d16963603869ce71a49f2c78d91016641492147081054a7183846a5a709aa2a6151e1074221137203e6a1d70e94b4485cb0012d16a80c161000164b48338b56350d38ea4c34375f10688c7cb9e45a50861d77c50c15484e1a9038d1108026994054e264005d70c7298268931157092c410a9c544100184538f
              else
                if c < 5 then
                  if c < 4 then
                    0x225e51a9d15a619a49ea0e7d162891a0285c2912a1d89c18426120566a80d58c7d62ea5e68e40828dd54aa0f91e88b24c3c802201c8847019264563a31284634dc3a66814a07cb79c6494925c43a561a40628379868f18c7e22504270c47011452ce5a02dc4dfa1b28d31f98b01f3c4743a47a1372318f50c0999034c21096580028234105567cd6975010cc9d231170b
                  else
                    0x1248c5017827c96913659a915a420a6708a2863e900c089609304a8a0d09226644d0a933298dc6df9246283567a08e610a7a53df4692480806df1a24a824e48695a41a90e2032da442694329a1e34f2900e49847cf7595a80d581944f05d26715a5498026196dca8d6d82a4a813dc9279e26569cc9a645281a22a324a5d0591a80096d132479e953a4d58919745008a822
                else
                  if c < 6 then
                    0x2680705e25051f10c3a771d26134a5c57637001e34814927e638945134d34c5aa10840d3a191d0d539480e4c785349549e5571d6a8d81c488480046182a483570c64489e03c92df547a8c2079597e69544a77166595988058a82619c03a414a2c815e8cc1e479b5844498a75e65924c7897a4761220c29320e89938c51d0226242982aa5468209975e749d64822180c102
                  else
                    0x1a46548193a96a8c8850e68616648a549f1540a08e334ba584a568c69f59f7ca7c49022e64500911a176a1876d86e03191e101231e2d26435d1a2024b0432943cb65d04d7453e1a5361d05f70229405d7c835931420b113a4b08715f50c5120c2a0670860a82a8019e28a2148691aa2801a2106881a626a50820460a8f6154dc9230a58897ca9cd20a1d330d9d27a2a01
            else
              if c < 3 then
                if c < 1 then
                  0x1e81b4de7e581da15a673e74627461d176221125b4954dfaa02cf9cd62a75f29f05794c1d77515859c488f9a51e84c124f3a9a099e228d2852a64cb1954c579a71088c44d546151a0831ca2861c7a66caa9540d49f222892a021e270b0530c64294142c129600d9670a31e02ca8d81985281857931521a131125d1c6200aa990d2e9095a1ba4939d1dd4c312255068e696
                else
                  if c < 2 then
                    0x539711a85092988900305f4061e175e646712896896366a9d75210978290332571535278b30b1290c25e94904a10dd75741ba599c36289c88879834913168823a5a8409378d75d3670dc2dda2028d7c974b86025415590339275e9671e200f5941db2a6a172e11029cc6226511427a26698a2294a115a1a8805a61e8115051921837250d2242a521c616325549e801564
                  else
                    0x1e4ea7e1955204523a815a928a9d44da35b3e94248054a15812df7d024b9054657813dc2148c930248896626305c19b0866022da2c082a7ea5020e132620528f81b2e972a9a90d7a4819f3e65da7d56d14203d46808dd19e9857a30d66611860579e16ea69629a38b783104a4780aa6399a32271b6842096965528cc5c169b6599287d88a07e03d58078893c386086a827
              else
                if c < 4 then
                  0x136065d40253994c24c0a054d898aa4c597a019ce41344b0004440230cd14981e14f28b49c08c88b78f6de60735a05268a689490316a9381b3e98de1622849428275561283c01103299a78200d02de50f346024a1c7d208d787a610e2a13a001d725f65b32844e29c60f50455034b4e65a51c971c2224269a95110e5a1974f10061c04571da8e60e12104f4d23d69926c5
                else
                  if c < 5 then
                    0x275cd2a05e76e008f440569a8f65848894598664aa430853c668d4ca7d64e48667c055e68594f54c2a464551c70d8e194ba932082e71dc68c98491934068daa28415463cd1dc45144530e3473d67d45931d47473848a356861b01d1245930d022086a44ca0e852a653d078441b22648070e0928c27481db960a648db11f2205c408f1003457cf8c8662904419a492903e7
                  else
                    0xb85516875c1cb45f15f0c625e10134d9e44904678513426233e5226100768a8d5c074f8e5704a510883dc91d11da4a2c98880602e01d955035189c31ba80143a4481f98f7950c27c4120241449a81a6794a1a468e8a86570db9835e076834f44a60c6e920301695121001305e0154db86700f4cc58504e46984568a3aaa09992029565a616ce0ea36431701862895e14a
        else
          if b < 7 then
            if b < 6 then
              if c < 2 then
                if c < 1 then
                  0x204011c81127c87953e44969996d81291838539a400f2a99c84969881e31028039e4589aa50530598e289f4903cea498657a014f0e819311388d6945e75905da69398524754e4162d9a66a43418452159a212278296836127a51887e27a78a0956999520aa31a7995a5f01521362a02134e8de2e152645b5055199d244a69f6a6220855a522d544c9577997829035a4461
                else
                  0x50456611d6438176569562a069a30784d7020674000e22567250467dd7c65a47d80073d78dd96a8a72c204c8d15d0111047a6905148f4e80484941de8c36e95ce14d1dd10f599488258a054df6c281e697a8c01e29b6095e67631096d334d85ca9b957aa29000d536372751c2c37970da4a97079581cc5405a444752226451169008a2577083d50da94939580344ea45
              else
                if c < 3 then
                  0x37536a26453d89849e050a05d3872c46175877de7a91d5809a4114a9014c45903cc48942a6c851834da5b89630ca9f8a03968264a1a6680aa4725640c901a5859325e60d1d75461c28033a661d58129e9c41c45489248c9740411700746a222db3c26223c32d839e7d53ea28a8e38c59d808a94358674556398e5a910b4c32e43dfa8081861270618915b76364c4a195b
                else
                  if c < 4 then
                    0x1250f2573de9815902408807d395da473aa65e7491535a170066260f38e6e041539034740d5916547a935c29165a9149497d22e1a412842d841495f6971a776502335a9667469c55515e951d8a62d034840804a7dc59e3dd5922926e320c32314688575499c9e230742158b1037df0c66dca0c04b85195a780320220a5e5670d950e12898b08730b0067ea8599a558795b
                  else
                    0x2868c50399ba8161f21389d15c59579e5c19420a30512a62150a93e29613426c92666a82a13481ca39e5574e358e5588d8a586de6d024058d8104842c769d1985a21d26630d09c87e010d4d78d79435c781b557501249a1a9171463559a62cb64b2d58a05004452c53d25128a82d596968f1846997c30e6998a0840e3838972577d1a189c261431794e91fa68360a11360
            else
              if c < 2 then
                if c < 1 then
                  0x165cf20760840152668786052432975e5568d67cd20c04844a25761324324b92a1a71a9956a9f4e42d661130ca4f3937570821aa0214179605a762021da4a1d32d17ca4dea9d4ca7993dd94114a7831dd6119da42365514f00688f7d976909fa565e164ba9b54a0641286179469528d65c960a2cb863548a8a9c26154d9726a0341251d6652242ea1e011e7ea042016895
                else
                  0xe2522137de34c4e8000a8530b65a9cc0aa8cb80b0e41877c610115a42304d352251624518353a199953d854c4653850527e385f2e7a937c60583a448789f3551885597628478a660b5838a39db8cc843a8a19089e7da615266a5b4d092746336974c9cf7a42a48d2644a91800a071d64ca96515875ea1f79c08b40212911321ca4d99710d8038632d2152106825448406
              else
                if c < 3 then
                  0x1ba083dd1425d67d73a06a56693c498329771b8cd8607d83832275474432c242139b9254cc812aa172418299970c9e209b9430c60d108a31a8e15e760e9c47c25207d31829882d06027409cb3c730a0803c149c2e93d02243941e66883a66110918a08a28017697a21c786a3458a014a5476cc48e75b8dca62a1b28d85d0d31142ce2218cd75a8d710668a8674d591e7a7
                else
                  0x996aa487d13954a69e468734751c40e9894a774e75f000020404801228a66a488891de7db8571525a78e192a42911626281d8412d11527c005b5018832138176d9a0f70244c5e15570e82937c72541483011131a534a78b79e6cd30f8027d25df4893615e38d838350965d7cb69f11c2263051829643467e704f5944ca4a89157ceaa325959844729214701a3a7285612
          else
            if b < 8 then
              if c < 1 then
                0x2894f541aa31c758b8aa44e88c05a5911c43d12401d298a5a41c1a8ea1ca580677cf0189049445684218046a23d5a1a6a75cc6546c66671dba8e9e05a36a42253402654e69e398356818d18a4d51de88b0670663566169284911485c23120d26655122d82aa3425de80b0c52a0aa218f047146a8e6565d18076aa5226558245591a70071017100a759781488a4c822418f
              else
                if c < 2 then
                  0x265000210410e4393a1e39a35a65742910234c20b4c96963a800d0e30e16887e54e28d264e3913106c182324a1673aa34200c5ca7e71c55229593aa41751816711c6a135aa9741f49519ea686cda4599b3dc340a803d28998de71469270e5cd1888183e1a6224e055783a6a9e402544d84e4d89e93e32a048a19ba4704455674b8dd7a055794c24e59f6a22db70d643257
                else
                  0x1410511d80a7d079d79e1aa1ca09650c1677da622290a864a57423e00cc2d16dc9207c20a41095cb0c78022431803a215649299768306858f81aa5c4c4767a1950d81428988915a9aa2e370790f70324a24944c80f766763a632555c4217a0e5e96523618a16e89697a45e36e024b94a24f4a814a30b8520079827c475d8483d68242de3c1a476291945498888d99cba06
            else
              if b < 9 then
                if c < 1 then
                  0xd94b2215db76a69ba9ba639562dd75998f2c10673e02641cf0e75855c01cb5d0a5f9083537d149f6db6414cf54e84908a8a861faa49a51591a706134331909b944650158a4961b2c57203d759a7907d84d75955475231488d58594611452a404f2576c254f98284d80c28d48b54278b56a9a656989f4122832070d85262a025c5cf90f556725a03922897266223595241
                else
                  0x1eaaa21425b326aa46541a988910c1567e93d72463e579d4ce94888a6299627579e82247108e268b29e9d068f4e56e40a83d59477069099890947230aa08901715d4dc64e8c69298134d04d574b8dc84e3a979b7684100a01dc35c8da198498423383a18a6426631d76548a79c2e426434019400e4e31474a86079c50cd3492da1157a60960138eaa9018b95f30c898242
              else
                0x2200308348b48b9692a49a360b32152279b50170b91c504aa68da21a26a7df7de5241044600558ca15c1939643a79567007d40a45965183e47167a64252156c858f8ea6575827c34c86a934f91d2118cf6d53a50922628cc09540925d5250db91f64a5da45b9ca5569d135c75aa6190096974f65920230d9618997df4155d83dc4220c59cd0c378c3dc706166a5044f72a
    else
      if a < 12 then
        if b < 4 then
          if b < 2 then
            if b < 1 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0xa31790374c0c811364b7461c858f8038807db40729959386936768c8cf8555a26e916920f440a807153c42172596114e131a0472949099d365b9415cb8239a7aa0a1c81251068b6cc70a44d7119c9aa60470d98c94637147960c17a38011833d139132228a6caa570ce9227e889b11265d1e1423a2a3654c624d21c84d39b5870637a136451f7528e840b94231d59d91e
                  else
                    0x25a20397029690a8894c6a53cc16704ba2310724b2c59cb15e123764a862803c87a9a8489ea959195dd4067cd94fa958217178d17da08170938e8623aa42272130532166080e5a52cd3988811d05530e93498655e92cf513a991a95874635c965864a8e846502728a20c9e87512a62863de6948d69e69134de161392822a9f72964498ca4799b54d1508e1a412d4a4e811
                else
                  if c < 3 then
                    0x451e5e61853a26935c39cc1522aa6c4351a5339c1e18532887960a959b69c4e8515a4d2e79981977ce08f6d71de30e1696097c710b5db9a164270d84c6aa5e93870e805d151a59212a5c0c93a88a52d3aa84d320342911b42238b8d4a92a8285fa6719e95702a36490478d7a26cf6e242798382900d4a65409e02e084504b4400050de2e7a538850104e95a1aaa54f129
                  else
                    0x128e65de9a11273e344f05c0c06ea0459e12519a52d3a8d61f4d149319b1a979c9170426a8a267e53d14ca94d26a15a7e90065193269211092d63d33e68554111880827c46521e535281f8153a11dd0aa5dc09e0dd403589a5e85f1171e34590a059861900324d3d890b6a91859457496e8785469a4836810a84711c45541741b706a2aa890289919cc4a79d998c8606e9
              else
                if c < 6 then
                  if c < 5 then
                    0x1c65722719a00e39d24e7a274202a38920e866126642085a603c72903e05616dca8992194e14e44b26620e0266460406c5a9e48229da451ca18a55218d9e0a569192236626d92400498899c619a51b4ca40d15096918305aa88a6120e18b5466277063e261da254d779e06680c82a2da4a808e303a1b949aa66475cc46156a54b1cb4da4a07886588596a52e60456178c9
                  else
                    0x22761a9b6221db1e30cc3a58ca68609c81288952835e95c10b78209f44138361c50539e8644cd0210a40436264010df5d988d95e0917dd4963c94635541e80012e591829718731c4587e10630068246e19d76c409488b622a4818702905b49d6a24e24520e1102a1aa02217019a1120c34868874c0278614182cb7a824839351f95098928094f2253cc4ca4c931d116485
                else
                  if c < 7 then
                    0x168358334a85e99b7a55e59683d03d31810cfa917185688d5856a2484376745f448066965a1f05e08392288e7659e29043836d14c93114d845c3d864b4585810d159b96518609a4541600893c36e329b7198892e21642092441c75a998a46680784a41a7058860914983c776074e0242d1aa70478c008425238aa9605728e66978a18f7a65690a49a57481983989579e1
                  else
                    if c < 8 then
                      0x555158842141214a944a105c6aaa3d058020f61e56175d36614b92438315b4674427048671c309a2584d81826c81db8a07da5e68554534a276970e55e4a1a4944b7595e061090f88c3ea9a112638c76a5a655065946454134f0514c721685b657a5e69a8997a232a1aa717415059189856a919e454b81c4a350e20d9e850ca690ca106a2a8e968f39889e00894600d3e2
                    else
                      0x2701c1e94909a208e4ea8a53d07596ca99451188558e78d01c51c7260491d582a39115f3e68a1a6031340021754b1d668c2910e960b9c424812891c44f7440467831602291aa1464e435841276998948ca202551ca21098d39d3de1c556018024802049565b9db88754a0c46cd95c15c721aa1401a694c57db8513d40427cb255a551df70981d41c61814c859683a634cb
            else
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x1e9a635e2620974cc71d40e467295a1088981a1a00cd6c80d55206164d44e41893d010c7040de2d71da88858478aa1009532105124f56a7636cb6245c59dc6d049a3aa64a6438458881229e62051100ea6574da6669832c04103439e67015113a55cb0cb04b1c112a79482598450310e92024485e8869cd1962412537826962e920b2923a36d67d491f64c7a8969388a0c
                  else
                    0x2438474f68e8121c389511139f6cf14e4964a21a40cb0565d92191991933e328f4df31780748b762298a0885b709240a950cb5cd886419a88582aa242509d01f501a8c25d4e041c18f20426498569a5c74dd4e036969e04b81d41f1dc6e35aa09740085550e9601aa71936a6ca9a38c77dd5c214d9281987e91a830f0c30c092845b99a6d524062541b88a6055df2e5386
                else
                  if c < 3 then
                    0x1814a89c15fa1c3d82dca11543a590953e07528cc19701441158f09560e6867c371146a2027ca3811d18e1a073d21a37262e17631163423cc0c09934d82e08aa20d0a4a962981e47a404426554d91e50a95688969632039c5625863952219d52820da6cea650d84d57a4007a471439c305591e05c94a6683c57cb48850d255a0c0e9a1c0108d415499224a98b2a34665c2
                  else
                    0x12055248947793528a1e6de8593a6a9305039e98b08972768180c1475059128238c179e1d402890218c4228044c159570e8c539420f22709c2aa8c018c3843847aa2e865a80901624f2439a47d614761f0627c19e72a650828d2935da51c8a40873877c85670964cf0206967cf5c3664253a4b15d20151d504a4701e001660a675a865c4e86cf5e56e230f6a88c26a409c
              else
                if c < 6 then
                  if c < 5 then
                    0x445f4ce92068b22500f8987e71426518834a59a54090080e194ba5c22028b2a97e26241ca5e289660b7da2470cb98e05429522166288c8933297867635d1a578593633156970df9cb08686a9c98464061a300d823a543203cb5226e27c65247912922983a9919a0c5e9a8845d2892c94c93216d245b5908446c56991cc9901e61c84535620950868c87c634b5e47934c4
                  else
                    0x21dd75b8de7de8927ca34619e0dfa055166403050569a204b2e849d0813a40090480d285850f94f0a97c468d6a7a6964648c6cf4526dc9df9e238119c8070085473946df51e0d16561232660135d69d37a80886a0999a4918d0189c71a159c01c2c430b02888a59f99719d521a4f61ca8612989670d18d86670158f9d14e846660a4816502954916a6a8840a065956759
                else
                  if c < 7 then
                    0x2384a6973c77510240916a770d64a1ea8d04c53c6a5d8104d226614a981a26a251d03df59752126342a1cf5e425669f30a6638045644a93806a70e11546aa8539873c72d53439a641d7c6826557a0f1162e12c705254c68a781aa669d998a588147265ca66a48c91e4a898d261a5a8c119811e2963db18045d01495315a39c58f84585659e9452aa85b19378b58b7d03c9
                  else
                    0x329269e8035a28a86ce9425080836447017892187884d35d73947650472266e722a5640105a0813aa65cd0469093e12800c78d07e31c060c3253837000d55d196551e80374a45b3dea9390350a05c9523619980866c25937881e639630441d9241840937821d84028a9359a9189d4e57a12a4a9b51e78ca5c7922467860a39414464696266d7a474597c511b09c05e2df
          else
            if b < 3 then
              if c < 3 then
                if c < 1 then
                  0x1c0e88de29506366024b5a560c5a9424220350a5045f424466a5a0257ce2875c162184428ca1008d8439cc5cc35851634d0a309f7257e46dc4da88549830806049e6dd2678d0a5f79964a0094c53e95185824ca6c369c0913c95498c78290850a4653263024aa221f0674de30b06844d00339f3668d20c874e1c48208a441b8450208e44671d6966a0e2854e94d860b00b
                else
                  if c < 2 then
                    0x56234e17177894531dc04f78ca4028b4cdaa35c1a8381c34035e5d61d3522a1ba9f21910558e59f7257899e088c921992092484013642a25416a9792785089b791a0d76301c6c025ea801e265b12630b35d2dea4d9de0271d234b11f7da14a7db08d9297032c29da99c1890955da80d2123682e19c855e6d95444cc2459501095d36de10f88d84a2d34e75291c144d1d9
                  else
                    0x1b89f580a1406aa4c68878702520d9244d712905156a22a0e631d0c76203c68e0a57a48281a4c0828828d68cb2c56631c295f302992466a508eaa169954dc4686699176c85e3a214178e08472105c901e65b897258949740609a9404230331c95a4dd4c28e55027402ca50b1ce3435135947047189a23c28014a39e81a68616d681700e3955913884d764b05571f806a5c
              else
                if c < 5 then
                  if c < 4 then
                    0xf26180581d45785234918c9a661b4d116332a5a041e69562479674e74a6dc54a4187123073cd84a9ea7d80e4a275d441f06155c2da3214262a1a578e361432642992130c14226180ba4879e4db42511c55255599962321e49239da0a7c970b76aa590695d96d43018411284875983aa05e7569d53836112101404a1a4a99628c1053c61532a96a239a6458130dd8d094e
                  else
                    0x24a0631c9925994e6327a8b4938d8a220a33aa3917a43431678ca4110d8aa70d15d74dc26475170e56996561415c156a4986932a94550e5e95039d09cd4541cb2454e884e34531595f9991d421535d8d924335815464d402021a0342509b989a5a5c00a184959c6a74cd5100e245fa0d7c43db1979e20de40002231778c445408051352597a9e48c601a5a79f780443029
                else
                  if c < 6 then
                    0xa9db09176459b3c85984e041160a715051a023d54d28e212495e7484d358b9d10114644c17d58a27444e6144a260595a39d24208109e708770d66949208590211691c1d48dc6853136dc5e14c380d9c189f41989c2185419cd3843961956084e5a978438c346865a3ca9db1555c38988629e82d13575120950d48233d08db355064a4f79ba9f79e7556224d0a6148b897
                  else
                    0xd3a446221a69e920903199155a499440d9a448d20e935ba683938200de748555a1b60109f3c419f1453102cd65d5e540d59d8459464e046145ba476a04239838a8084aa708c5167ca5862669dc7886d28083e7a960e490c3de5e31d98571923e984396931125309b4c561576555496289a09f38354f1c932790310020e0d750f6694c93480a59283a66db28308410960c
            else
              if c < 3 then
                if c < 1 then
                  0x48e65e55d80f0e86a550d74c4de4a715a90c00a85082496990e10f9657511231e616a2934a44865de14c08e1551851e081f8e431e91170509599415d3511c54168c4144a5161f91ea8c71a18d36a3646a784f2849279e98c48e80899dd00d9d43998e540b16a19618f48570b7ca3db0c35c30088c155e0cc61a85c70280b7862ca49ca1b99b9c99038c95599d11ce7d5
                else
                  if c < 2 then
                    0xa1e63095015cb48b7127064016166279e679aa8a9625528255d03100207293e22965100808635836cd32a44412a3eaa9b94559d86011b99004240e6e14a7aa781f28b3cb41c4445cb1633d488b69d31f4c91431e621ba0a59686075a1214a13a192a4ea115a0a34428b695492a891699c18425911de80c86916584c1d238c0423637a92942c30d49843278218634e0297
                  else
                    0x2036a28028f15b4e889e2c580c3927e438e6d084530d6c0a451c86049198c055e5600262e74d9a5715e16052050722a5d7019323a8808108048e1252599c7469a6244d9910d47425d67181a1481a8132861e4041286562060410c11893aa4df096a6444998660039561364b09a9c990d15495341e05618f6936d745360f4db8d444544d0a38da320a0e5870ca5418c4655
              else
                if c < 4 then
                  0x2a68d7039d7a8c45f19aa528e74001a216611459075182229f8df8d2326199a0d86432724c6447ce6e01505d326866176600381e36a6c591c29e7cd1913a9804a636890e229e5ce15a4e095d38360e15b00b38b1db34914489f2106290990883d712564705958059998e1c159f98a6872e679966599562909551d3cd44b4495a01df8668411ea42a78f2dc99805461245c
                else
                  if c < 5 then
                    0x2461a0e618530d5ea2dc39d5579663291d93a18556ce2a58904d371b9d85154df810622025a063daa6665b1d7a0a28320a6cba4759c0d86d2a1f8473d2a148d7797759aa66a381ba195c836a6cf2090064a3a5f7218680c200c86729f84b9c92d8a261e065098f0a38009e695b2849cb11d192a4426886708a8e06d22278c43a998f40da5f51e5613cd6238a429856aaa0
                  else
                    0x1c41d8c79d74044695c38970832a41e174762388f7d408626265d9252d81a580f5073cb8522d50278c836764270299775c6433174858e59830a471145545d3144080818de3d01e24e38d72df98601b650a149171a5a169da96a60b76a88940e95038059d8c77d119ca491a91a29972617202dd4150d179e693a5f5181e278f3249c55a54c5955841a81a8c64d9e82c9148
        else
          if b < 6 then
            if b < 5 then
              if c < 2 then
                if c < 1 then
                  0x104086136de7e545b5522e94473a876134e6266e59cb2254c20a75635cf9aa304a04055363343686a4a44f51435c7c908b906a022574e06938e224ca438c904224e3469c46a954e7ca04754e21f2d79a91c72a09013450c19550e772512a35f7e385325b89a9599d38212e23a68c95cf4414ea0498df21f451366a6491a29c8020c272269422a2572d30964578242a6320
                else
                  0x254811e92c77a7a966df54585260a809a1d6916d74648939c296508090305c12462049144d6a086482a153a558648e80d955f3499cd8d68e091e1e73c70042ea1680093a299391d91419d8db6e9a831ca31159c2265123283d69819ce71d1d070875a10d9465c05823a74da64574ca490d85ca65b0213c5116117067a8c0caa8c61b067153652a4134a09f7cc2d8a82050
              else
                if c < 3 then
                  0x1b4c728416848839854986629e689454784a0a3060d941441c9aa897a960e21d3a8f36a6423c79c35e945b9249c82d346828121b29a24c16871434c6cb85e4183286e551a96214008f1036961107831d448c3dc0931a271925148154b75f08f40b2567da0838cc60792340d50b1478004611838569c13517c505980994714358538d2892897d49a85da1d80a03c43cb907
                else
                  if c < 4 then
                    0x23a4a40349f78416521a86a5567647e870f880564645193586a4540a2e265c4922140c02889470c28600ca2e93a39d72141a53ce4130c112880974c9dc8df4df52606014016764e2a524380a24f4406e01c355e2914a4428a1b29a347a682d21407d099275791d3d864e3e458a6a13152cca598021618aa2aa75a01168129e269548a2160556339510b2e25da3d0694191
                  else
                    0x2074606275f5c96e16da2591616035e42c20d07875e055b3d23187e251f0e492330f9de49865d24a21ea1674b3a0a93a1619e2591a79d83a810924d4860845422e97127aa2046d81d03592c34c106770d78e20f19d4d60211147066406aa7976284e94832a67d26e78c919534c051aa808f464a1d5953041924602c16cc5d35e36623813dd303163155119642a822e9348
            else
              if c < 2 then
                if c < 1 then
                  0x15e95607c05eaa2096568f71b4da3039d216799a5829516401594e30570904d84683082d9a4205315a29351f65685585a8a238e7661832cc4487e981c6a562a1e001649c1062e136149c5614e6a53099a47a850ea4e68638ea1611111aa6cf1ce3d861f3927a751774b2561c2821a0054c64b1801068c4993342862355a9900a68b30564848835452752440a1d204731e
                else
                  0x157d095c38a08559b2a16d204a28c69a36981e9cf6578c88050118d9a4608465d754a64627742925906712362a116687c225568981b68a4cd94524a41d8198e730268d0aa61ba5b8e630e59968f0575967dd2d5a1d964a450c40a6323a1b58d247a528ca8441d964b50361976110d3e5a582a13153df49f44d495a5934600a1690405da997140a0e49c4c430751c003154
              else
                if c < 3 then
                  0xe75825784590d44f3e76464910c43857690a235721b4d290435924e0c40e61890e11267e646052756104a3a55e96ce8174d79d57846507a19609ce3d915208008e944a237473dc2419106c74e405031d94950b8115079a184b2cc9a06072cc28951771e7a419e45134559928da459909da31915505b09175251f22095745f951a999c838f21c4905937db595a5285a7a3
                else
                  0x175d842a1db82978a26395f1980634a44853caaa268fa908893870a63ea5989497ce35698379da680159009944d751296002145f15375a40679591c49d1df1e76e618e4d99616190111087621dd1802c880a6aa8c0245a8a38d75a485a573e251f22919050e38e9839e878c6d3a8b01b9643c618f20a45f1529472155150e66149912045dd3251d6a4534d3190261437e9
          else
            if b < 7 then
              if c < 1 then
                0x2111a48b04c9d2a436cd9523e168998a3111c99d349121f84c4a2aa87cb209806aa4a4d4e75035140512822891181230159439618c124d00d9da5851608e1a5c99d25b5aa9d25812d158229c9e59e03d842321c5c85a209829c80e3e584b58d445a415db10f89564e34165b4d15d195891b3413c04c69232270e77a6a0258daa718b32955d3a39563604592899a561fa56
              else
                if c < 2 then
                  0xb3e63036636d87542a601169168561399c9021601c966830a12a8168001234aa5468d062a70a59658145d61d20538e32a0d70e75841a21140a63da90221a1167e08c12667d060931235519525c0d768320a9906e005298948b12a112a9e12084502a9851d248d15c357442481752a506e35992247d28280a21146a172494a09148924504daa735fa1080149a88031348b
                else
                  0x25aa474810ea0d98a60d38e9a91212d73212c32ce71d0804de61c2a679c1db594328a9516306364d64d18b8e74475d76c700866659791d6d34a27cc59744e7644c468ba123818db80811e3df14320420614c16358b6a30982e49922552204184840a541f0463007a53933aa66694a5dc54c1e38ea54a35911455ba617d87e33423025d0327352a1e1077a95a48641e27aa
            else
              if b < 8 then
                if c < 1 then
                  0x1140f5197df865a5a4a899e1e67c295a9c92506479254d151e90c353a0f8923198d89653e76c64e20d372895098021021e91d0c96914664d37805c98249e1586a577683c72136890537688e518334024299530161f84a9d24047dc05880d78931c99a80d8667902699661246198808940a445b6da29348b86762a3864c078c0a92544a682a9a9a984875a02905c32d5204
                else
                  0x1e2cd6e838291c5511a75db24c98f3cb5aa39e9c7a033c9a49800389a002d26c05494244187a10c5980a649d20a375216a91f2174580278565804a780656634555e3084579c010619626665410a6dfa070458408d820389c78b6a62df8a78046866e424498660b29c8492d552a8000a564f9e069a14765aa4225b2dd2a200749b5d67a03537d11d00433d63419420695e1
              else
                0x288292405202d7a2955d7d980269c1973d472572148e9164d894921865f2240217094dc8835435cda9e9660dc7169598db9292400a089f7868d481e002a687156dd48e64515c11760419f5a80ea9015dc162946aa0205a49652a0785602834290118860835e3d049721455f608aa13ce7dc88280409189120028c21c0a83cd2884186c39525265cc4cf36700e9563663a3
      else
        if a < 13 then
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x6a27aa26cd3583590179de50f31b4c5a246c30c710f58255966908086a08e0c79ea70341506a4c34802a622641f34e7ca54655239b48c0db460a5876861a21268210a70e20030776289321e2221625df693117887541a10aa06c86981932dd8876d03dd8160687e81687a4527505a9455218871e1c75441d598b2cd5000689d399f8e00e944834191944f49635a3ce38d
                    else
                      0x1d8ca3117275dd6c02e3515322a2a7440877451834599405514976cb80895f02054b6111e70053010981617e71988ca78774782680f8c914e8d33cfa9a74b79294e7a9381aa56aa86065e313a8a5937059249a130481242790f55b2c89652964093da2c43e924ca601671da90450615939b9562539c622858ca160e83c642511d64e7cc4841155de6d4617785410a132a7
                  else
                    if c < 3 then
                      0x25492a6029604e1df15611f11f1219d800779949b3a22a6a668685df95694f3e726a8414cb51e89c71676979a18e24c24f70805811229e09da4d5e820265a64624a30d4cb4260210d79dd1158a34628c55e1a8509d68e8040002550605db903428956a2aa8940d6a11688e520ea0f1424e71a2a852c43123da9159a195c60a68271f7c7227a931923c14db70d8674dd4e6
                    else
                      0x41ea5a5aaa3143152874a479865b05b2a39227673431021465d85d75e26d419a0983928aa84d2ea55da9225651f78932a5982907d68143080213563a11a04e06538623181a55a29d15897a86d54da7a56626071814a17e38d661c8d324949631154b24401c95806a31950620a0c4a0e91e4dc1285205a15a18658c521565259e6c79e378b6d8085a9a586a1194d2a8059
                else
                  if c < 6 then
                    if c < 5 then
                      0x201e34940156a65171df26a2a3a8c3901c97581299113cd35b5613e65228d8618229a83454a953245a62020db3952499086973cf5a02422c56c47544d86c63222477d52c41de8cb20d3901c94de58e320a979c845760120b6492c388e4c25e401335ca4f1ce60501a9480242e84198272658d129775654e69a21866a6458294df7e00a83cfaa13472e49a02a025a7e87cb
                    else
                      0x1471e49a40a6db6965a436939b3805df91674f39940234722701f2118e07491dc7952031d44875c921e5056e75a91e42d64241a93d53621e66a750308c650745001483162201a578a928781c89f1c27da01215f09114b514a144877453c55ea2088a124ca0e85a9d0a086e73c811b60b4880524aa583757203047503a9d49462806131140d2db6d3a401d5a0714da02805
                  else
                    if c < 7 then
                      0x1290004c4e2384411a257cd0936a41d83185df3857dd59d6a715561371c6957e37985a50dfa23144aa381d5d344400b89e59465a8e109e84d5e96278c754561115914c3c99a569775848a18ba569cd0602c7065a463dd0a1688614a5308c9416d60c38446e9a5e3cc1677988da3965cb90392265c7835a015905d44e34c40968060b18f6243547560959dc358a1f85a30d
                    else
                      0x93932220218028dc95aa8608954198572671205108825248b08958a54529b5113c998aa1e92205c65550055b92760508e4d296706882325b7e388508e6805615c964d69f89559578a1e96c02254057c9a624a52963858de18e1c44977955477507634e34206db1553973069db85f99c54da0f7e669340865f4859c394b4c13987948961612ea4da91f3e9a4b22a40d056
              else
                if c < 3 then
                  if c < 1 then
                    0xe8a568b8c56024d641908b8643aaa6318c21d99c6e819904daa999771384a61c84d7239d9a01a1a72336926992592584198d5c93d3a081640976e628e35a28d55d21339a6d67187868063962890aa3a60e44a680e89f2a96de76128712a9170a54a80214577682604689d29a886259621c0243553651dd4667c304619b2e88cd20c85ea442993e5a0879f9d79976a4711
                  else
                    if c < 2 then
                      0x1f1280028c99d265f88d5981c171f0457dd98364e86030c09600f6ea39c21359e84930001f7962063a7a849174c418426280902296874172571e442683047056a936d23688937931d42935a0161359716764a0878d52925b69c19280f2da607225aa5402a0d28c8e31457127cb10838c2428c56d2942859a640454292a6a5d663a6455e8963d394b8968992e761396aa27
                    else
                      0x293e161080c1d339a06950b697514091a4c54210d29b64945759f45384aa454a782098e8592d2297485756a471426c159864f05545786730e9d4a0e315aa8516008a5f9690047d85605d1448a919e684368a09c1caaa9916348845928756a8d2a21dc294a0a1dca1675680920251232a3190d238a18d1ca6d831f49081f848a9464690209a7250dd9ca0545ce844013781
                else
                  if c < 5 then
                    if c < 4 then
                      0x204012c826a0116065424074923a538b64e1484cf6c874f6a070f31a58d9a26050501423c42077a164e39934981531b1946cda036aa2884ce4917690513130e50648cc0829647267e27d190588a90f21a5e61166201de762a156276d661c1e14401857998a04a39ea0e36945de6446920d889e2107ca6c285206469661952414a7d2aa67241459240c2a9a10d5089c90a1
                    else
                      0x1a29671e4197669e95594614924dc60a5505907a67237e20cb24d38f7004a598520161a641a1801f5242d94e24d540a4001e93c022a36289329704c384158947602144a8a14e352184a96a809e080874a64b74940e2e57519d785c75a59f9a810ea201d164a4da2e15d028288c3ca69155a140a83a0415b55841d2998637c71121428241d06881c85042878a5691828657
                  else
                    if c < 6 then
                      0x18a39558ea02389751e3664a081d925a184da30d9980548dd2d09e109c2915968c486664d15b10b9570577997559128dd7e53a009186830268014d8aa8675007602de705a1a5403df6e039d28b14c81984601660818200c36311325e7ce90b5844535c786079498790208604f4a35df7529156620cd3591265c41ea68e2544da15538a59245648c5258595217c570d45f
                    else
                      0x1135208534b0d718519540e00761474d7417481e256a183424994a1609176a5460186657e90aa1880592c6785a8a20711d4171a934a0949a88814541502c99c444f0ca552124aa32c244b02862244215e9cf5996c82e70d67c976714b5471c69877928c19a91cc0cd60150d6683c59111e939c1e59c7a1a9e871189d90e2156c420c09225e18d4682502e985ca5075b852
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x197159563442884cf04101765a5264a0a0e9de8e114c3a94e8424851681a0025144a4ca85b3648a479f8c69565410a02544cb31f44805a1a15df69955125d11524c60aa2245c65122839e8d84da70521940a1551c91441d10616237c11574e57977226973489c40695506d99980d085366a6e222510969280c3cf85c8cdaa8a691c43282e505ea4265e45874700315f449
                  else
                    if c < 2 then
                      0x1642025d05f44b3cb2197e046a1c86269608e70175801863458d89478d79c66278434e9852917a997515879daa15a4ba1daa25170c589264039a4e704d75da8a6667c921950f9c39487c669c5892cc65aa53a08826a021201034e254626251a7a17cd49d5d84ea7663ce99219048f7df39f9c46621a61256d35a931a1aa6299daa0310859658642764c49f74d25d30055f
                    else
                      0x1b7a112a8628d5856a4709d91d9ea1cd8c655559e8859209441578130c8941a297d72525d20972858097e390b00d1932463676d484a56031b7e01aa2680958169402613e71c25e40a21d99955162d89e17c189915d15a4d931b5903888d95477253a13db2db0e74c56881e5561a4aa142e791b1025850495a654b2a199e30605c3c53a52cf99f5e29c321962785b64a321
                else
                  if c < 4 then
                    0xb3d63e199281c4c179530e95864a4071d014f51b96318b7458159d90a810626712589934c461a4661104a88c41a44f0d079a3c128602964f1c59c20a8aa5a641c196049a3c324e2e245d72978905034e9936855dc3228572a989d8da9c31406dc0e8058195986a998168cf9d874b185a1a7a2169210a0d40a9a981f0c61192263dba0c34d504a9324210e5a82a2390704
                  else
                    if c < 5 then
                      0x86d20588c82457c84128087dd2118e338a49c9535a82cc45f4d5a069c764291921aa805672e24c94d429505921f9984c270912009d2103801544426029a024a40024408875740291a08b6447522cd1c614b7ce9846cf30019c09326275450e55019a9df41e88e22715518248038c4698aa129a178c760831e6979a62d679424126815e3cb38884a9c65a37ea76a88440b
                    else
                      0xda6555501a8e06224495e768281701405920f6e958a20e9638c2a4250809550784802999695145262182254e1266a056650f7294a42253620240824408c7311a9c7e821621534c5aa9619e52698df247a966a99e20e14c52d9567aa040875319465028c2a62ea16610d28ca0c0183083e96c350a643751121949a0090572209a5d22db72736a9628e740f34b8dc35d4dd
              else
                if c < 2 then
                  if c < 1 then
                    0x46db6e16625c571140a11e0535042c4a501185864e85889cb2a82d22db01d0de7d824802559e6d394020409c9c869425a5e0610868a839e14249056887aa509914a096d824c3530876a040f3d82dd3e00470a7a1a1055cb395a837d255b99790f184906256191a030044485854d37c58a049734d64e7d06ca3e18e4a15a9a1a578e6260cf2c130c954899014a4c25e4e5
                  else
                    0x1c10a6c8385a2958c49864529021c54818f01e6182d129142688e9d87a94c940d7c7a08418554a27629a6969e12835a74604aa9728da9f6005e405f0cb58f4123df28808338d1881137261e49485cc1da500a9d2544a18e11df2a99048c74a06405a70cf28d6ce05b74920971f91e41b2cb52a7601d24de39aa8b08704425d3d57e4a96088825a574df74e4d05568681c0
                else
                  if c < 3 then
                    0x1d5926586418024dc44e55098f52681a253785a097217e90111445c34863e029d19951516529f0277d011279e1cf024704743a977e571b54fa048560d17d028f10a1c82a61511987e690c69c60b85c7681189e81d839d4caa0f26960901d3d241582a9a742926332800c7954d4a529a75df28ca991251d34970d82263cb0ce3994573a410424a6c82016176527524aa166
                  else
                    if c < 4 then
                      0x126d64d19d25555547dc3a11944e96a188d7df3a92dd44a22a8a032699e122a2504c31551b229a8d4e292571d442a2691a99aa916d34e60dc7197474c290661c14191c2856555520cc28ea9429160248e0c098a9975979148df1193217a13923a96117ce61c7cf1caa629d44c9347000a6a60826550734c56718d91c5593e54868511893439606087c58e90154e804fa61
                    else
                      0x2074c4c13114e306929446290440d31f5a528d1cf49079d2184e964d8820d27a0648a580e731486255201e067a8310d0664918200e30465e44c10403071d425459f987a844a5a6542745b36340c1640449e3a1c76100c9cc847a484d555a64f0c27daaa1386544289043a270816e02651576d675a8dca92946aa83105e3a5c2e61833079a53529497870a269921d0d02cf
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0x100db08a9e079b4dc1de5643e12206a8a21714a4b8c5985a213d1191a439233c80a5a293e508a6d010b243788a9d9995d19927ca64f4d93a20cca2202a4d330710d80c3682004a94051586813df91451c40278a962a591240d959b96610c62635c1dba0968880304030ba448ce11818e3c965b7cd35494b4980892572cd2e23864616180465cc8572573e36a400a84134e
                  else
                    0x2498e5cb569a5375205d60c2e985f2c941a95b520a69a5b5113241490e88098dc9d514d4d1913a0f1d25d62a66615ce81e2039a4a187a751555339869345d84d0118d909c8dca898063c168979241960d9dda511088a8a2556a8927029420003cb88e05f0c56e70652170e25285e049c94b1cca5e5cf6982c17c16c256839884e3a545e6d124a35649a10712839e2c5141
                else
                  if c < 3 then
                    0x150c1506232a91221dc90a59c3177241483d134012866a70784231895b28950da0b7d774a10a8e00616028436945231210e784022995961a49f26711892160b3482642a928ca442824e68d861009a4e354352212850a7196d8a9088c99b2a8a1071724a2067613906de9251a1264562541a8d2d43054009140da5c282731795105d900551a1840da28a28588a2750561b
                  else
                    0x1758571320a819402aaa7208429515804d528825499241f46591a80189d39915f89999796049c4d50265642d31c779785d7a504ca1b70d71699c9a18e99260e78a535d2952e225428065815a04414d6c27d530b4a37d33673e72c046760c79a4943e406674c94a04c3677a23a602421595295f267a563409c2a141100676ca79430411c8e41a3a1c0e7361022a4440c6cb
              else
                if c < 1 then
                  0x1438d8192ce3c008942492384b1e14e49db46621d09c68b784720507a2601311964c4427e868021b9428c1284a604643a59a369835ca208a690b3089a744d11618f3e40491dc22a6c26c779598a46169f25c2a831d24c301285a0d68c3cf3024069cb9c22042587a621a719a0511b26241849600985341164d9028a00825d9a6689d6a77886d18674657643c26144493c4
                else
                  if c < 2 then
                    0x41d02455d56c956654e15f6c11c07c11129d956290075780014d98401a14196940e4529260588e589544e19b2581845a24a864b2db2d9459999a8a8838e71630113060a539336725e9c611f26a96921850a966a0096114c747aa18a598832570b4413068d40a39c528721f41e024a145682d38471c04448180cc19644e2c090261465920f5648c2226595320a8441ea8e
                  else
                    0x198170d620e4853218ea8cda1f8e11219d699a1975243cc50c26749a5114995d24a68264682c14a979649ba1f65c65c15c14104044b8546a665f69f5d695fa5440340d8a75056e69db3115e02c38108c59e31ca2478d04dd60d8578dd90a64ea49222a2689a49e5604ce6684517a875f2c39417584d751142204e4da3ca08aa09a5a8203996cd007a095e641f4c558b568
            else
              if b < 7 then
                if c < 1 then
                  0x11a915087142a68871417aa36390f3a98613532dc088965a2a1524c4281422a06458463090706326026a037475906a242465f8df1888458127d914c0605961cb6250061880e94a92d235941668551e72548c62648730740984f7993670c531388d40854e306001207243895a074868923a2a534aa00e14c05a4a79df40e383583740a266c8562a095c86e181c9c675d3cf
                else
                  0xc7550906072252058d50075e3101629441710a265179d362a0867528e96505d36c31cd69d7c726505729f961a075ce2e829492424ea4f8c324d80e40fa25a5c655a9705c9d0759a63360a57a4959376885405ea280c518014a8555277d21e46db90440d760858514a8868e882a139479cda6241042a76600938c15b45658a11f468a514975582c319d66284935a6a9317
              else
                0x1e44c49905219d2943541931a55695e89457870c75dc6262e51e538aa62347704667724aa58e97611972cc62392990ea0890340611c78f25299a49404d41f95e2128873482e72481a14a9069a1740d48b02075a629a9438135195418328e84654d45121c6d994a0d056681c59684f80d8c179f2c14e4a0c988aa010f8c34d71c67e49d548c65f0c236924e79d8920847a0
        else
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x1ca02761791662282a579627c52892e41e07400e11dd96328360f7556859426885a49d134974b24a04171208035164672a2a188c01d1046e924e0a014401000ea1a6c23a25154534d738f5c34a80416e62c40c9201a0d38111396421a5e47d73851d120d0d60db209359623a1d84470c66844a4251623813e04226910db89799aa9455a4623dc7a11989578245c3a5f61c
                else
                  if c < 2 then
                    0x123e53a20220dc5617e6513359882562a813c09244e015a2946e998e52685a5cf80628895761b5566a65d51823082c92e89e285d9476670a9407a4b2486613824e78080c95e64db8265698672a47022e668f11c6c130b7c05c56a49142e054f4e431c7d794498a7503d48d21e98545e1295596822a671225907a6746a5aa122802a602774331e75c6517e09639c10940c5
                  else
                    0x1c6831e09029a45e189160d6054896cd1da0606a798b31656278189f5e94832d0017a8716661555a1d56654005812db81c9d22da26059e88b4478659412c2766a011d009c597a4ba0478a80880d4e679a20b96008c56920999354c1aa946a8f19700c2c77a5356a0452055c9d869e6144190046cdaa15594065a42911e01a8616a44a5f2a15d28561e6a480a639d92725f
              else
                if c < 5 then
                  if c < 4 then
                    0x170156554c77599e79805846dc1920a44999a35690943c6620a61783147714a1e2a084a750056aa01d80497d28c33875964cb1134663ce5d90a63837e159c9212e9aa30e26a581912079b25395f7aa68e697619a28940400a9385319090731516560fa5b42816920b3c528a9032198d10db36322744e7a9209a4a35d1e34cd30e7856d71db841a8b4d53e2a882c059e50e
                  else
                    0xf2aa91f66734500a1816cc5629c85285826c01e9a0900e7c708690c70105c4dfa600d974410c20b3a69a14a231f29d0996273da61c1d47ca3d79270e059c29452444c5229d22cd0d840d2557a235c0cb4018ce56a7e37e490d0609a936329798146139648b88969108869c31489034500422889f8535800234a626084784998b44b02158c45b4dc39301b25475359d201
                else
                  if c < 6 then
                    0xb24d2e64cf6569d3a9335615c8c995b1a93c67a451588f31d49668f0853a639485035e0d30855646cf6118ca4d049e089259a4e59011175278e5a19c755c30f7c0442a5a4cf61faaa3014025e100710a5c93541094e42867535989a6a4a08c56189518d28320d4a67550ea2e370f69b6ce6e609a58690e7094cb7cc49a5d59df4511504e81619103cb1843aa75b4ca829
                  else
                    0x2029b08a5241082d90e30245ca7de1d8a2810634521c5227512574dc55069315d0685a24e084284b58b71998a6a00201104660aa41a38c3a0914094111a4a94758389929449f68768319d9636267e32550a12a57c18961a78445004a63a930c725315a688c788004c0d9aa951305844d69d14b3249d63686e71cc6839ca00465a2cd5de72735a38171a00180884d94305b
            else
              if b < 2 then
                if c < 3 then
                  if c < 1 then
                    0x10a8a6d28a05a24c56472dd44e5118e046549aa1b75641a7c88d5aaa0c8284000297a961830a44a7aa661339f3c932a2830839a73a100f82324e5cf7164c001f8d44e97683536e55da20040899d41249c94f1d69032549a170c1079440950051284d26a02d10561886e312000714b48da166a35432c369270ba130692530c124c1845d76678020189633aa00c81f0e16d5
                  else
                    if c < 2 then
                      0x518e89e96228398c6a87c8a2a4237518899d67c15921ce7c741886982154668021e4557661694dc1c85cc90641f6aa28c54b7d48d504848986a9a19c279334aa869cc9a17635d429e88d9058013631293e36e59c61d134616a94655b9a278daa25cfaa644e95818c90050420a2928093ca65642624c2a445c045a5b48a79f3e616818a1810e75074186e936445f30e18d
                    else
                      0xd25124011415b16890e4a30d2a2345346324e02a28f2d6603366a842566e47648a01698233d45d34464a73909c23d61172d77597530870191239057c760958f3149cb0c839035416392308690609f24932921c7cc5485e14056da6dfa5a0070c85624de2c8409259206093a284006040a38589e30460d741d31274c06a5a0a5a968a1c49b594301057a0b1a97619a9410
                else
                  if c < 4 then
                    0x939306561b85841958a8008256487a68435e534b78fa435d93e22909ca0e3a626d39cbaa828470f590043640006a5101545189c423181a0751b0274466c85eaa1e52909305a5d665e5c50439092d1a206d695e15f0c72574e978758f81c96a2e5a0f9696026950a574e6121219ce1436db6084893df0138891066cda260997835823172893495da4c76931a23ca09d588
                  else
                    if c < 5 then
                      0x59e829815c0e33021d91c5a8179320641870ca9869369d41f6095d20a55c231c78c76994596375e2cf89a2a5aa45a676081849c7d4a9b14316331d66339c1c308c6ea49f7de2dd08441728261975f60871c0181de14fa8a68b1036da0589032934de41a4a4721a6054e0674157255cf9877091dc3d38c082a90214e06072966459a9592696988844d73ea65ca4c4e8887
                    else
                      0x11192821a570658c138055f32121f5a57d78da69aa9c15c29da228686aaa940096490aa99a6e204488878745434c6ca45222036250e1cc7675150ea25498f1a498ba2665185b34a3994e37923c121b89d40c71450894a523257108a6779b5a87539c728258b7a664010961880c59f8153e45232081489d5a08198740794a883692588653284244a40ca8829053884a11c1
              else
                if c < 2 then
                  if c < 1 then
                    0x1620b8458a009aa4808b04a7ea68f25169e0aa45501d51d9440537e22149df181a009162c25e14079853d92d222694a35e31c3d09676443069894592ce7958490e4916a9448a3486292519890557168626aa89335454c78e2d5a4e6c14e556598b24f8ea8000c412891ba0f78d8003592cd3203c13d19d7a4c7416996171c48e93da1a464c7512096870e091678e6cf785
                  else
                    0x2a62342021881c71a41284938891f3e690e3da7d51a095135f9435df4052cf6066065d54972180d83a4368a8d39b5c61db25b0435822dd55070471aa638d42d2a82849a8359f4644dda9799e79194a5864672dc48c85e3c395f30012105d2e80a1a9685079f9d600d4df7c84d65573a688679c8a004fa9a69a52a3298e90174a992520c4df2a850a3aa55d95f50e0c84a6
                else
                  if c < 3 then
                    0x1d64a7607675c69d850d98a0d59462c12963687054cb5146de9cd10579388b408a0d3170017a63076163c55115606ca0e4a187027640d292478e55a38488da1d3d21a388d74ba0918a5e8a07a132632825028518575de6c62dc1876c6881a1676705368e65b5cf0520647533829d98d7217914a4c9a11df2117a559185d4db6d424291c30aa564c85160a415431999161f
                  else
                    if c < 4 then
                      0x57151ce893aa17a3816a0f0957c909834c74374050ca0da874269de9e564d1860221a415e55490b51960d541989a925e205366139d24298a5ce69220038f8a351e6141c56a08c83074c54e58838501885027449a176670a1e510f79788d4004a54166dc61058d30c09911c8549572652461c059f18c9a35db6161267292426829514a89d818425828da4921f14849e184
                    else
                      0xc4dbaa700f3a91425039875814ca21b9e29435dc9e478c3d315729449b7117e2a4b25f6d62106d768e7a631c7cf5492440d421ea5e7239d4a508036297d99259559494d09205e4212a4024708009b0155451d29aa6ca7112aa09f7e49e59081415e934e48a582aa838f6a002288498f3c67e624819d68d79c60705748e3549c80d80e84cb0de51c31705a12614f586799
          else
            if b < 5 then
              if b < 4 then
                if c < 2 then
                  if c < 1 then
                    0x11e966a2e29e23001285210012d420a2455a81597a339e36745761184474f8ea49d7e71a32d544b30c24e3228c87d718a7dc19515494f8cb3275924c8720a0355e8996815ce25762a20e84d8e76159e2a5419f29f68e9d114651b0dba1f70a7015c464c8e0a50a816a0946a516261c45d608d76485b5c220da1080aa172a14a36a460926a8c715b10e39326a9c71444e1
                  else
                    0x206c926134271c2d12dc32529974525f4c63458485e915694d4e874f5c84df6aa98a3e3592aa64e882556a3c909699995f1459c995e19609c4579590a68858e778ca5545e4037ca60454e0279579130d470b9dda46a879417696e779f1e2a094523aa4982e90297e7a1040c2171e1a674655d414e857a192ce8e55128575e89417ea31592350e85455758224842a9de656
                else
                  if c < 3 then
                    0x700939551d45c1a674218014c6db743792a9931936215805e8867c129e5e840990b9a255b1234de7dd5a7a090d854409d4e5a4760926358da1a6cc0039637c781449d36a5585a78265219c904120285c4c41280575817a136185956646020490b11ba4244312a2e49e80863c016694099400ba646e73cb38f1980634296aa9a03e29d04961c18847c060255f012a8e15e
                  else
                    0x1d49968b81d5555860655e94a579938c95e99609d3415dc9a76679ca39b7cb18c882596a4e65275a79a51e7e10c882855554f28c50d212095310a176687418c43d41171d071d9872c59013df2a48549042c695c85c05754879e49e94f80a4097e39019ce81f6cd5550a52c49455513501dc5d13038882975200c8766a85a0f9d601009d0957a304141e0a67207c5988644
              else
                if c < 1 then
                  0x1325668d1dfa9c81578ca8d21e9513159e042176521b5299c268706345b5939230624899c954c216706aa764715e3df0c04c07da7822db24b3e12cb4ce81d3086cc0537dda1aa014850044888986178594241816590cea8b11b09e6de9aa8676ca8437922a704f119a236d25e574e383aa924b9d620f2220668249a289179302711c62730e60ca167830c318a14f72261e
                else
                  if c < 2 then
                    0x1d3948040e12a76491138100c72521588df15b46800309e64748274e69ba5ba4280f79c85e2935cb6de2cb34e55e1e346930f8e214f5e66532e395f6156e82ea5a885b8042208849a27cd8823d16088e760345005669945c6dc6d862a6a66558837850056833569980ce5636595576582820245a59a87a7093745561a9e723897a0c8876c01c546534c89b7024a12c9297
                  else
                    0x2270d0e41d572660450a9653448cd3df32598008d78350158360d1a634da958d49886c79110ca78e7068aa00b4548517597c4aa838611618305028b20c4c304a11b8d8818714901657012a99004407a0b3136464a649e80b0188e25e61c4058a0e38690d0069174492184037597e03894c68677628925695e54a4168a135805145e80dc1a09cf66835c88249946429799d
            else
              if b < 6 then
                if c < 1 then
                  0x2a28c9ca65b4a55de7048d52a189458704d2040a23da05a94620d5202cb4a22650185d05e738330684c3d37e178750fa278d468c9d75c25876e82588159a80603017d09078d995966a94c923aa12889086a56a32a452184c25c39e4df0522562c96514279045506ce6a23688e59c76617d674d0c84609016449dd166a450cb7909a47da89b59195f7ea8c38d47c480a199
                else
                  0x814a64b7c191b0e82cd94f50691ca939eaa141a57485809296575807c821581169869c4cc2140ca24355d70a5936a13a53210a874f1417a85062d09828881405a57e28cf38b1e508710240a28a708951463a906cfa567a73027a640752010d89f9a45d18cf65958e01e2e69c14271122617221437104d98c88517177da9497de68939678368294c2289aa60378414766a
              else
                0x231072867a78a05cc6dd98b52a15699b4df0051ce49aa0318b74c4202c058f4527d54224a46a40c180859e843841a0e1648622cd9a05d661d10c9037e37274208c854f10e62555248c24025e2a52431c49a62dc866a0405c92844d0e47c95c2a6a4a360895198f1672dc0c83982a580c5921a94e44221149159292a88079289452e97c38275c354b3d588d8d40926aa822
  else
    if a < 17 then
      if a < 15 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0x1728676994c40741899018410114c1e65c1aa995da52a616da5848dd4905148d0515281569a1541d3196db21639d1a332a0540cd4439848c37c56626577d864841a5690a069da22a074c17119c021101ba538e879c84ea1f6651694e546829535a1a881da0072252522599044509b11a01e62258a72062a12280f6932df8da41239975784c9e119d8a444935e1913042c8
              else
                if c < 2 then
                  0x2a6de1ca01945f09379b8e351624b24e6602e1a196d79a635464f76345e52518271431a78c5982030c89259a494ca1a31f3096064084814164e70ea9914d15861aa8d96d785339684f5477d59595de16a1128097e6a985a922766202268a29319ba6394d65004e51e0403a36197839064217576660a2a693946c344d99998854504008d34a45f7292db0e10a325f74ea86
                else
                  0x1f8c12454a7a1f1df9a7a16312928653091515a441262515014277574877e7a9c9851683450833545db46025341c7dd3c83c604b58f01c0d73c40e44836445036685df52a4a640b44e9e7690aa655e71f6847628e359e01e2ce48e0835cda9129f58412729589b0d20a85895985e74625879ea9496612642902d565570d9aa8c60092e572394181d7980e745d3a960f8a4
            else
              if c < 4 then
                0x177cf6a09175968821ce75e7e38572187a175a9207d14a70032da12719c9a049a3569095874c34036028824aa1468c37cc0247d95dd21999954f8128865412907a02953a42448d9743405440569a6045c68f4865df64219172a4042e45152a42e78864152e011619f3a56c47d00cd85b5609c810c5c440492256526356410735486098c8a661a4076900996d01db5d2796
              else
                if c < 5 then
                  0x4a420803048a49cc4d49c08698042a2a604843ce5e02281655225156c72d7a5060e44b60c0461e67de58c8a768d59b3e361d342261a1c99711f2a70e73245d300f68c7d08640a415e3d52a710861f6555119693d61c38d17948143ea1099a16d341a9e19dc65f35632990d46390c48e1e72699611206243634d21ea91d68ea1214e59c7a2602a2a31019075378e7dc924
                else
                  0x2a4155c1a623d351e194a02522a9370f0904a96589a04524cb2da5e88e34186cda5259b2579099cb22088d5ce34b8a82de44d4c21268da5209c56e04e0967a4530c2d57589c53495de3a9aa7a0e1e1192303aa39e77408ea94e39e45f2538d46455087de855282041a884d15ea9a51064561c38a96d260a62a15b8999a62a232118d2499a3266a8b56a94461f30388a829
          else
            if b < 2 then
              if c < 2 then
                if c < 1 then
                  0x39164d73188422870a378950458050f24635f887a8a61159e65e3837095da2e279058224451ba6aa9f5c1a1041e81f1d280328d753aa10863880cb9a13616867140d68c51554067a4128a44a893467464115901468105d64c00d16a7a0b9639638213013daa1d7819e755fa144e158b60b3d3619498a0c8da5c485b3810960185004242224271cf98764c34669fa908c9
                else
                  0x186db55b40a2145c541285384c88805811e0908050c84e13e056a41c61105f4087e27cc98845e85699070e9216802171e534361f1a370144c20221c6e65a21a658a7619a31ca8c01c181089c04c0d19041d626aa0311595a8df8ce7aa41d6820c61048c90d37d52161cd5e820518036784d4cb6546dfa5e36aa804936d68ce8580cd6cb20149414d8238d1a4238612aa41
              else
                if c < 3 then
                  0xda477565266cc4466a919a4cf8d044f99b2cd4e94dc8c035a90c71f3db2e29447a22a985450699f3041df55772a75368198c69066204e7c600955fa4829a1a03c704844559ca47a04a1e9246a78443442e100ca188448c1aa39966c61ce2e7844715a2611a0268e208234e1e189b69e95881b99d54c6562c60870a160b20c02215074186a3a039632560225f5939cc458
                else
                  if c < 4 then
                    0x276d66e50635ea065a839138c970190434669c6619e400a14a2c05817947d454962a7665239235e8a281935e08e23216aa15c2ce4ce32930a74e6c235e6504a790742531f1518db4413e83ca85531a3da3493de88d5570944261029698807d191fa298037aa51e22a48b9d20d476579ba942c7789a8c7971d12df4525042147d178b7159c17960229d068170da83a9f6cf
                  else
                    0x143997cb94aa0c0d58130998966d30658ce3e96812cb6633ce36a94994139730041358e98339352571115c0d288e09044014455660158945255e0069e6a0e8954d29d21063211c90436544e13804974d26c744610328994d90d18135c14b9c58856e83026248cc49e46578d58e2814859e654b94c2a97220697c60d9a8a4c81267c09589a64dda80a5231d4120246c2497
            else
              if c < 2 then
                if c < 1 then
                  0x25a951882e59205aa66744a6cfa4b8dfaa92892655173868c52912096e0a0f41b7d015679148f95942421825a4df56769350d00e9d77c34267456920d145c1852aa3a6a109e81088d740619a14d14242910550869254824639a2a715289b18a1c72127995975d47190527864e720ea05a501976dc7d018d49e9188448883935c10c2a5c2a62a55043db8c939e0d94aa904
                else
                  0x201ce7851574035ce55b24230539854f84c224a5f6866881024278cd99014901b9cd8e758138481a0d189e26278691e90a84771d79295364e0611016013089087577e38e18239a635a5a05409e318914c2574dd8276d7a68a1e45108b99775a3042662d840401e3c94c101c88fa4da59a9a46658f5494d23682511989d13496a92c52cc544247a212de1525205d44a34d8
              else
                if c < 3 then
                  0xe3e71ce91b800a0a45daa604d359241a1b40b0480da40e50861370e8e202989ea842ea9690ca5449cd9e435c420a637e48987c075d00d59c0102418a58876d05449e02db15a21249e11c8d384a1558cf6d55e20c81d02d94c17d99c829e9c034e8901d7943445a282537635dc71e8e11d43d08222998a45453521e16e710d0a30a32e6a4b0cd56905614149280162a042
                else
                  0x212090e5624709321a8e5e521f81252069018d3939565d82e796a25a9602e03ce4d676028069f522a2956426460e01684156a143a97397710a9078870509778da677695c925d2092436a14248626922d7097a28a0c90469aa5600620f35978b515991a1f7970428219d83a16db1e5a1c2d49cd7619867237c41586a83a2a8d5938954a22689c1952a2a0135093e58c315c
        else
          if b < 4 then
            if c < 1 then
              0xb70d36335b4189e379885ea06a159661d574d4829580a31e508706760241e2d040940a41a3495cf4a9550506421865a4d31a0d39278e561f26780a0284d23c30a34692d15284522d796590a54a30821016a4dd05041415a086a8c7e6a0152391121d1a79e16430a174318f5c9716a696a972786aa2111a39351c8974e13a81874407991df7549687885c685e4933a061a
            else
              if c < 2 then
                0x98219982455e08088289c81917826aa062a818de1c32e57c4a4aa622e4943a0791e3d62cd41828701c9208cf41490672a7aa0496db5d344ea187a46e36237264844e26404671580477d46e819068a14d1888292a968c36084c70f9651181da62999c283a622286c97d668675266a5211573a92c241798ea503dc2ea3297c15e90d159796a6aa82a1020d6413704118620
              else
                0x2864f3491247e5a1a0157ca9859447880153078a13960d99151169092c488b8c25436e39087146651849537a929c3004a151e50925492432600215761e88f6c19246487d39d380a9ca0c2996a9ea679d091330d11611f76821758a89798b9dda140e061919d1a19034e87945cb9a35e44847596209e696884c38481f5de9d12e99261a10873171107e258339d70721f368
          else
            if b < 5 then
              if c < 1 then
                0xc54460f54c9e17e20ea20921f9e898954f9d10ce82624e19f3c1350a5a9591575dc7682c89190d87401948631d97c74022d464258589e8047436178864084457a03d10c78c274545c6282006cb3a814ca028a91007e5167a4774e42788841a308908212198a9199f6d61a47d66a029e7c128235f9e494d82095920659b0c544f745945a88423a0e0489e13c106532441b
              else
                0x18155a978de5277253d492640b8d4aa479478c1cf21195da275e281479308f0e93d369b2de00288210521091e79c956388a4c7d525b3a67c484b5d581d14464b747a0050f7c61241850dca268e41064175473e84a83647d596850506a51ca27410a014e78969e915d4cd2cf28360d61858aa089e7881895a5fa439e458f59d20605484a7dc94f44b8635048d27922d9917
            else
              0xb95f3818507c750f06034d25a5879d101f3019197287d469a9165e47cb71849715f82661762314649b51e78b5cd1573c3a619d27091cb48f7a281a99f240aa505570f3c600e91aa4996095738248398d66636341c04d34ba8a18128c8606e094b0870084650d56ea9129211621cd1a4a26729a4c8e34585e53a00c96d71da6e21c86202d78580e445b5864ce612422614
      else
        if a < 16 then
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x2165028a6629160c65887935801a46426677954539ca38f742215a182ca8d88a14a29484427426168e25e48ea15601956172a0c20e40822064ce30888b7a911370aa5662992330f9229080251425df527166a0c70f0280c738196765d10d15859e4583899218501013967c01454027652c10e486a0d6096802a087df45c24b8c209e01f40900239c84ca0a4d5a093e0522
                else
                  0x2168a49e78b06952279e68396a89458e6c5aa635a8cf4102244998088897e82de4617148844a1784555a60782a4e1aa1dd58e244a040e69824d58cd9e784251908c1144cf2ea95e81b29140a2c391931728366a81980b88a05619e392a521d7810a0d3520471509de42744a1993c75204ce7429513037d399630f6031965425c594b24442a546a0850ca547691d921e2c3
              else
                if c < 3 then
                  0x217cd0cf54514e52680f2e355108268e5815231c38c26986178905a69964dea8432774f94466a8c11697483073c90193a19510513ea5d40ca9a87cf8284561849014a10660cb7d38933d27635817462462d06ea6ea20e71455769d20d7598d2a112141e9224a53a1c8c040c45080d6027d54a4282a8d448757296708559a0639ba9508985e1c799d6d92c77a345f757902
                else
                  if c < 4 then
                    0x294e0a881408a76c380609a25d9996a84615c29597411c751a2c830d6e945210905999a7051c6549563a0f14d72a1940ea944aaa05124e3288403600092cb4e3608381a18363a4129e74b4889416e6a8a14e6138dc06764e8a5a6214c6889a3252a604480c34927105d49a185a70a92070b5e44ce16a7a9a888653558016522582456cb5cd38d3849898e1781406700419
                  else
                    0x167087c285b58f78279ca9a8da6d470006990e9d191e15986026029e1cda2084050a5dd9ce5e205d5910527671a85666e55228411913c6a294c7783449697a053a29a449924b164a85a632183434871013923922d321066921a291a661691d25d154e61c212a2649998c6d38a34526c08043e684339aa2a2977ce2cc80e0d21a90e474669838b6cf46845716780239d557
            else
              if c < 2 then
                if c < 1 then
                  0xb9976972533819413985550a100e5ce1d9661a9a08919431994a98e9e24138841ca05b39f3838cd6e17c0a10754a0c28089d15a32a41d34674f4a0a4635310e8837a9752aa04243812250a3017a055007dc61974a1592186232e88821163a3a070089483cd698a182e8a096cc7014c575f88391425590575e45899861f68ca10a9b0663d581a8c600081ea0b8e24a33c7
                else
                  0x1f2dc20ca0c8cd65c35a7618175e85e82939d089e9434d932a9050de2226d82452241d85d771c9c625b6c5199012a59a8a1c37216c00648237480d620465366a3e228459784b163a1a6558de7980d28a19017037a9a09a001885c9706912a1761598a7cc940759a183e77e582468b19a41171f2599518061dc99615262221c56736a81641b92299111044aa504cc3c24ea
              else
                if c < 3 then
                  0x68496dc24c3147e318838c85f51e50c3255265a810f98666a6c73ce4610cc5991a194da4a95754061459a7a390b1cf4199cc7085e380864e3e85203945c458aa644d09e825b1a0a6a8c578384528d0db5dc3d27e21a228fa1c74741f7858c39c702104c7606a698991092090b0c39863e205628b0496c64c45e75dfa6619418e95e5814174870c56529871811e05c4094
                else
                  0x280d68890685d22097a859b61f7d324b6cd75389581358651031388b81e2a61e82215d2a9d6028d39e299b8d59955e45d836658120405b588a958402498a00c879596a605648a4195f2927958671ca3906939cb3cba218ea41d5a95c4766a1665875e6e0a07826a818238cc21565445e60b1196ea8516617901c735246849a39650890ea163575a324b7c90d33047286dd
          else
            if b < 3 then
              if c < 1 then
                0x189620267883c82df2973c51013a346092858795e59b69b2e73103203d55523a306a99666a4585237902677dc66a3e585ba0aa5d859aa394b3ce91419f886015920341887a4b7e53e55223476e24c740260e00d3815a6847a4f0d83d951561a66a4c14e40892635e7a9e3572485077ca727119a6918830449169205a6e97444e334f9596252e320d18ea1989791e5de8cb
              else
                if c < 2 then
                  0x1d34c79b78e62021c8cb1a025fa5c28e4e58a37606092147a22c95d54c13846ce6938dc01da2101a7436a87e26946d864b92232752969a9867622120de59a3299297449526e58479877992d241439901a3908d76186555407dd4862ce12471d5901c854e0582639d925d21c11d14379d91e0111494ea616a088d131345475fa0780594588c8cc88238f5de52596321610e
                else
                  0x163d98409538c67c63ce1d174fa6964830b90a59e6e81467a978382a303268a4096951121b9d12266e62da7e42854d18513266c4a2539a89514f09a7e170b31e9c24e25921110a528034a6096da5008d095d7df7d269e1e6a0f0e101b55fa2760850b41a20f05a3d54104800ca8149cc7e009b9d476462a66934d2816434e0aa79e131d26598a74121f6a90dc88f1487c3
            else
              if b < 4 then
                if c < 1 then
                  0x257692638527053e25574cd3840179c73e25e09673d8a1e844a08284a4e3c909161f70c0d63013d806690418b55d54242469514c1240dba2954b5024d208b1139688c10cc6084640a1a558834a14549a11284a64c80042c631761e4d809a82369b3d7302a5c6491a0889a9068105e3c76dc9e336659f0469527dd1c3291945aa642098165f5cb59c6c97a58a61a84513d6
                else
                  0x191a42d514650610055248184a2e50c75192a834024a41314d98620b1a3a0aa4f351610206a0521e5c870d74f18b31d7233286147cd22166234c3237a8a425a24d1a099a165e5cca1601aaa318f85718449624132850a50a9e73a355d5595d27c565a84e6dd02239f4da79f20a02688734a3d494031756539978c31f34159a4275a990d5221556e848d6e54e662665f9d9
              else
                0x28a588dd81235c1054a901550d80f02989ca5c407a4c9154e36e492779698f9c715f00d0063cd1cc80382502538946828ba2210506379825f3c81879db84c61929f69a45d98e6cf3c762172a4d655b3d18624582e901384d8c88e37073c93a42209a49649091cf0812056925211ca6597de29582632a30951631845a0ca48a5513897d46884ea34824676604d9e295e746
        else
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0xa7626cf7d67d1041a5654776550975a4637670c23ca99d5916c196348285d2975945ce3583cf18965e893a4110e2c2491a9259224b72669845e0aa3e19815a835278a5c47253dd5289c08100059de41d15658305e503a5394820c6874900d88ca7596525006595d49522182d624c61579b18a44f7642c06e580c2531257d394211755e8da9de803a0454c69d91da11aa0
                else
                  0x1a6a60847290982a195a65e564a61a0265a3528c305a4df40a2560487020c9a4b7167a93dd71389280f9838439410251501d9a1936a7e054c4203939a989a821a2415b859a295dc4487a230448a6c075988c69622aaa979f98c0c47de00359d0c54e26c55e978819795f7064c69479c41119829a384d2250221e63217da4c065a4cb225a409194c55010194a70670e2725
              else
                if c < 3 then
                  0x4690a1a0d429c948580491068a1c85f79111e0ce5220894ca61ba5c45d8db99225565e729a498649a78d49ce3992847d67408e83423de714a62a818e780981c0551a87d89009155a90e41a30228db8298d91de39420470270a06452869c7065041155125e16970d98df88946424b90505372a08f6e15458864917e01091929a62da24000b69c4c610da4b3cc1d131b31b
                else
                  0x41644078584565a07a355058d20aa1c0aa855a06a9500b65e1915157c04c33835162985610a688a31c9c57e362194681a55a0170682212c79187499da84878715e6c2923a8d7903484c24df56218694ea178cb9c08aa56689215a5006288500438894a69dc3d755f9c572104b39c75372448e2a71e0386006a104c7a6055768e50c2241061d2280a5a1091155df14848c
            else
              if c < 1 then
                0x2328418f6182452011e53652df39866249f9205877985a27c13402c26cf4e0355154a1071855f0a81d112968961c92a95b21475b91a85498160070418c8429d5555a035215233eaa6030e7a365091960744b1a590d84c3559a64973a10555d87454864d01285059cb4c301a7e192680d96344b4d6a5770e2828906666cba886e956aa8e929387200a92a994154883c0a0f
              else
                if c < 2 then
                  0xa2204cc9cda9591c6caa8f808a235da0ca8dc78718888d54b22811b60616271151a6e272a4ce7a50896c56930808a67c26669e018580a6c02db91091325a6df4474932e10833e5a9010c5a3a671ca8604233c47c589e7d575d00d65f7514db05ba4e8c4814a618aa04f3292a628044b6c5a0e6e518410e78d7d94e884284d5d905461f6d62a80d84c085d2c876a047a57
                else
                  0x1778b84d0189e67052885812881883cb88340b5d09eaa0548161e5219e4a0298955205f4548898dfaa03e60e75d38c410726a0408592c93042266576a710b4442062230a468041479f4c48855184a138f6a37934c459644a1de8c340928b55698188304d3a545180711821c8430401898d694561d0234e562535501c1dd684a8810b8dc58835d60085f90b71340b0485a7
          else
            if b < 3 then
              if c < 1 then
                0x199dc91d81010d79788e714a913852d249a12245e61f8110c638e8dc84a45459a7d30250964e510a7e10c8380860561a8e0141c35262a21168669e44676c36dc4c78c99dc9110e55495c4aa854058a9c29c82c660c5e61db89659819b7db4d69696d35c534f96aa2225f6e09603061d63a84d14de84c05a32309aa626d9551a4518d358504a8e79565e6d22185dd523347
              else
                0x6a058d7166a785d427a5708885f1980db41f39f3487a168e89625e04d21149775734a04f9229448dc5ce3561891054540a78095864e5aa44a569664348d6440836e859e2213d65648c24288867a944f29775371b8020e2150406a4002411d19f78291470f00c61158fa9268224f2586890a02c1a2a7046a09834dc34b1a17633cb5986c905d1e84d612a50501e517994
            else
              0x368b79b1816c302982671d4046d261041838411d7e71de4516d32c37872477de4893939529c29847e6691652a4c1d911e4818a06df16679782868d348466aa42d09e374ca6074a36360d1c2a4a94c18d9430e71890c92d72a13a7a6016856329e1d85c47173d331c1003427672e301546848834b5db21e9d49ea55b4a10515c32c38228207883e9549982a289a401754d
    else
      if a < 18 then
        if b < 1 then
          if c < 1 then
            0x1814132884a6cc0584d22643e2a034e356512486a40b88f1046c82a92d305d41068a85522578274679f65125860a3a136379b40658b6992e59180447654683a274115414b00230d88e22950484e464a978901c232324e60b0da39805b4e73c805aa480061cfa836c585474954c9881c35db3637d60916c920b7a98564d86878809e95063c378011d10c7c89d89ea9aa3da
          else
            if c < 2 then
              0x719301b95e1e759514b7e2394a1b79839b3a955a3404e42da81c1ea8c51a191d9953c04509ca08d4cb3a23e2352a5489b9d222a50545839b8cda1939381a6464890c008b5930c004220c90610d52754518574d2a6328081a0c56820636535c5476468210534636097d652120d5e041a88684c7d7318a6864869275f04a41e6de9d64d58c41174cc6020a50e28d34c168d
            else
              0x1901c70352660711730318444a99f38044a6a426a8811a91495c55a4a5d3d57a734319d96904c5227581166940df246aa020f1a00468d28c99e474524b6e331e40f70d6125219524e00205e244e28884a91b7894166665289cb8cc3d26c144c4a53530230aa620a9f90caa885a3cb419740a8f7458583819094419d53d49427149cc16940615296a0952a3a4581584a4c5
        else
          if b < 2 then
            if c < 1 then
              0x6a9291598d60a9806170a62c87d79a84512963193a11a518546132176a71715a12065d65d9226a261508778d1a65d816a9df80e49d39b1d5727a5c84c0c01179682975e20255d6295a820dc0e92c32cb14190d7490e25d12859857ca74221d6907d610c7137099672e434d78779d86934726912485782884810180c04a2672aa84a1621264942d26dea818202cc40b84c
            else
              0xea279961049a37c595421901540485e12a79271965d2d41c114a5643a22e924198b3ea58886721575d7966a7949a1a8d74832257ea2617210e17441e401544c6976dd39d68922a18d40e3586dd4197e445e9c535d70154461e3dd16991e5e4243a83940488a5d8a581e04e51b6941cf7d9a803c34134606dc396a245599c94877115ca6834a64243018a888a6646031d8
          else
            0x1a5d664134a7e97aa48e986a0985f9ca25e9c9a4d78870f7099231ea9d10a220886901576710c7627c91409254db2dc8c15e40da3907650c15e53647415c50171488cb8d4585a633e2a8162a4e68da45811340549711025470ba898c37cf2c1a5d31d9819990e43dc9e11470207dc8c0199a2109a7a42c989126579b1a584884428211844e70c1d65a0086a8fa51a628e2
      else
        if a < 19 then
          if b < 1 then
            if c < 1 then
              0x174e024a69352a3421408d90e478065d26678f69e15029a3676591c9441a4e7e20891c97012905a474ba1d95959344ba023451e67d71271d19107c05d69a33d101434b913a2911268911c6a66c46238d78095a76c78a504d29d5e19844a2800292a8f41e967a9d32a7c588888a88284284998935d4883200161964c85e34a99808280837db6d90e719020950d290241810
            else
              0xb2a7a257988d75c890c9e1a876a03207a861a2046cb88319135261ba130123c04e132aa1429e2411c02c20126e206a0db99ea1e90504f28e7e35cea5d41958a3808c02520180cb1d77e57d9a0070b68f1df4e55205859c98e97866614805809233902669172e37dd82018ea894282564085d03a44083039a984ba94a683038c18947032e63da49e700a8e90d890998606
          else
            0x280e35c150e0289981884989604a099d3600296097628db6200c01d36a93947d854e29b6448e9a8e59404e1a24a97299597488812476085580dd56876054190a6c2752047559194697a8d4282514c87e458b3ce8dc6c51664a110d3c35597245c0a4f6d96c475174b82a8c81a9a470967c13d1a9b38b5e17e531f01d51628432831c2829d004a9259c660e3480a3949196
        else
          0x245105115269a435279c44051f41615664379456318a31b36258d8c47161c41c66585051640e2a1b1436450073e505e7e18d759714a38a69305a1047d515d49d146a0a0d498e14f8967193dd3e920a08ea690a830b163881a8726a25a81e58e54f9c88aa4436120993d94e71034267297c5a062809669dea641c031d8899ea68688c05a2e91901cb41e5d865c7965a4319

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 5120)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2560)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1280)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 640)) &&& 0xffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff
  let x := (x ||| (x <<< 320)) &&& 0xffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff
  let x := (x ||| (x <<< 160)) &&& 0xffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000ffffff
  let x := (x ||| (x <<< 80)) &&& 0xfff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff00000000000000000000fff
  let x := (x ||| (x <<< 40)) &&& 0x3f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f0000000000fc0000000003f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 43 46 63 1099511627775 193 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 50 :=
  certifiedLie 43 46 63 1099511627775 193 pick data valid

#print axioms TasakaFour.Packed.N050.iso
end TasakaFour.Packed.N050
