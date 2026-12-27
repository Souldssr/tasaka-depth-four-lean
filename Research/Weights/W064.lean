import FourLieCertificate

/-! Kernel-checked witness for weight 64. -/
namespace TasakaFour.Packed.N064
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 26 :=
  if i < 217 then
    if i < 108 then
      if i < 54 then
        if i < 27 then
          if i < 13 then
            if i < 6 then
              if i < 3 then
                if i < 1 then
                  ⟨0,1,0,25,rfl⟩
                else
                  if i < 2 then
                    ⟨0,1,1,24,rfl⟩
                  else
                    ⟨0,1,2,23,rfl⟩
              else
                if i < 4 then
                  ⟨0,1,3,22,rfl⟩
                else
                  if i < 5 then
                    ⟨0,1,4,21,rfl⟩
                  else
                    ⟨0,1,5,20,rfl⟩
            else
              if i < 9 then
                if i < 7 then
                  ⟨0,1,6,19,rfl⟩
                else
                  if i < 8 then
                    ⟨0,1,7,18,rfl⟩
                  else
                    ⟨0,1,8,17,rfl⟩
              else
                if i < 11 then
                  if i < 10 then
                    ⟨0,1,9,16,rfl⟩
                  else
                    ⟨0,1,10,15,rfl⟩
                else
                  if i < 12 then
                    ⟨0,1,11,14,rfl⟩
                  else
                    ⟨0,1,12,13,rfl⟩
          else
            if i < 20 then
              if i < 16 then
                if i < 14 then
                  ⟨0,1,13,12,rfl⟩
                else
                  if i < 15 then
                    ⟨0,1,14,11,rfl⟩
                  else
                    ⟨0,1,15,10,rfl⟩
              else
                if i < 18 then
                  if i < 17 then
                    ⟨0,1,16,9,rfl⟩
                  else
                    ⟨0,1,17,8,rfl⟩
                else
                  if i < 19 then
                    ⟨0,1,18,7,rfl⟩
                  else
                    ⟨0,1,19,6,rfl⟩
            else
              if i < 23 then
                if i < 21 then
                  ⟨0,1,20,5,rfl⟩
                else
                  if i < 22 then
                    ⟨0,1,21,4,rfl⟩
                  else
                    ⟨0,2,0,24,rfl⟩
              else
                if i < 25 then
                  if i < 24 then
                    ⟨0,2,1,23,rfl⟩
                  else
                    ⟨0,2,2,22,rfl⟩
                else
                  if i < 26 then
                    ⟨0,2,3,21,rfl⟩
                  else
                    ⟨0,2,4,20,rfl⟩
        else
          if i < 40 then
            if i < 33 then
              if i < 30 then
                if i < 28 then
                  ⟨0,2,5,19,rfl⟩
                else
                  if i < 29 then
                    ⟨0,2,6,18,rfl⟩
                  else
                    ⟨0,2,7,17,rfl⟩
              else
                if i < 31 then
                  ⟨0,2,8,16,rfl⟩
                else
                  if i < 32 then
                    ⟨0,2,9,15,rfl⟩
                  else
                    ⟨0,2,10,14,rfl⟩
            else
              if i < 36 then
                if i < 34 then
                  ⟨0,2,11,13,rfl⟩
                else
                  if i < 35 then
                    ⟨0,2,12,12,rfl⟩
                  else
                    ⟨0,2,13,11,rfl⟩
              else
                if i < 38 then
                  if i < 37 then
                    ⟨0,2,14,10,rfl⟩
                  else
                    ⟨0,2,15,9,rfl⟩
                else
                  if i < 39 then
                    ⟨0,2,16,8,rfl⟩
                  else
                    ⟨0,2,17,7,rfl⟩
          else
            if i < 47 then
              if i < 43 then
                if i < 41 then
                  ⟨0,2,18,6,rfl⟩
                else
                  if i < 42 then
                    ⟨0,2,19,5,rfl⟩
                  else
                    ⟨0,2,20,4,rfl⟩
              else
                if i < 45 then
                  if i < 44 then
                    ⟨0,3,1,22,rfl⟩
                  else
                    ⟨0,3,2,21,rfl⟩
                else
                  if i < 46 then
                    ⟨0,3,3,20,rfl⟩
                  else
                    ⟨0,3,4,19,rfl⟩
            else
              if i < 50 then
                if i < 48 then
                  ⟨0,3,5,18,rfl⟩
                else
                  if i < 49 then
                    ⟨0,3,6,17,rfl⟩
                  else
                    ⟨0,3,7,16,rfl⟩
              else
                if i < 52 then
                  if i < 51 then
                    ⟨0,3,8,15,rfl⟩
                  else
                    ⟨0,3,9,14,rfl⟩
                else
                  if i < 53 then
                    ⟨0,3,10,13,rfl⟩
                  else
                    ⟨0,3,11,12,rfl⟩
      else
        if i < 81 then
          if i < 67 then
            if i < 60 then
              if i < 57 then
                if i < 55 then
                  ⟨0,3,12,11,rfl⟩
                else
                  if i < 56 then
                    ⟨0,3,13,10,rfl⟩
                  else
                    ⟨0,3,14,9,rfl⟩
              else
                if i < 58 then
                  ⟨0,3,15,8,rfl⟩
                else
                  if i < 59 then
                    ⟨0,3,16,7,rfl⟩
                  else
                    ⟨0,3,17,6,rfl⟩
            else
              if i < 63 then
                if i < 61 then
                  ⟨0,3,18,5,rfl⟩
                else
                  if i < 62 then
                    ⟨0,3,19,4,rfl⟩
                  else
                    ⟨0,4,0,22,rfl⟩
              else
                if i < 65 then
                  if i < 64 then
                    ⟨0,4,1,21,rfl⟩
                  else
                    ⟨0,4,2,20,rfl⟩
                else
                  if i < 66 then
                    ⟨0,4,3,19,rfl⟩
                  else
                    ⟨0,4,4,18,rfl⟩
          else
            if i < 74 then
              if i < 70 then
                if i < 68 then
                  ⟨0,4,5,17,rfl⟩
                else
                  if i < 69 then
                    ⟨0,4,6,16,rfl⟩
                  else
                    ⟨0,4,7,15,rfl⟩
              else
                if i < 72 then
                  if i < 71 then
                    ⟨0,4,8,14,rfl⟩
                  else
                    ⟨0,4,9,13,rfl⟩
                else
                  if i < 73 then
                    ⟨0,4,10,12,rfl⟩
                  else
                    ⟨0,4,11,11,rfl⟩
            else
              if i < 77 then
                if i < 75 then
                  ⟨0,4,12,10,rfl⟩
                else
                  if i < 76 then
                    ⟨0,4,13,9,rfl⟩
                  else
                    ⟨0,4,14,8,rfl⟩
              else
                if i < 79 then
                  if i < 78 then
                    ⟨0,4,15,7,rfl⟩
                  else
                    ⟨0,4,16,6,rfl⟩
                else
                  if i < 80 then
                    ⟨0,4,17,5,rfl⟩
                  else
                    ⟨0,4,18,4,rfl⟩
        else
          if i < 94 then
            if i < 87 then
              if i < 84 then
                if i < 82 then
                  ⟨0,4,19,3,rfl⟩
                else
                  if i < 83 then
                    ⟨0,5,1,20,rfl⟩
                  else
                    ⟨0,5,2,19,rfl⟩
              else
                if i < 85 then
                  ⟨0,5,3,18,rfl⟩
                else
                  if i < 86 then
                    ⟨0,5,4,17,rfl⟩
                  else
                    ⟨0,5,5,16,rfl⟩
            else
              if i < 90 then
                if i < 88 then
                  ⟨0,5,6,15,rfl⟩
                else
                  if i < 89 then
                    ⟨0,5,7,14,rfl⟩
                  else
                    ⟨0,5,8,13,rfl⟩
              else
                if i < 92 then
                  if i < 91 then
                    ⟨0,5,9,12,rfl⟩
                  else
                    ⟨0,5,10,11,rfl⟩
                else
                  if i < 93 then
                    ⟨0,5,11,10,rfl⟩
                  else
                    ⟨0,5,12,9,rfl⟩
          else
            if i < 101 then
              if i < 97 then
                if i < 95 then
                  ⟨0,5,13,8,rfl⟩
                else
                  if i < 96 then
                    ⟨0,5,14,7,rfl⟩
                  else
                    ⟨0,5,15,6,rfl⟩
              else
                if i < 99 then
                  if i < 98 then
                    ⟨0,5,16,5,rfl⟩
                  else
                    ⟨0,5,17,4,rfl⟩
                else
                  if i < 100 then
                    ⟨0,6,1,19,rfl⟩
                  else
                    ⟨0,6,2,18,rfl⟩
            else
              if i < 104 then
                if i < 102 then
                  ⟨0,6,3,17,rfl⟩
                else
                  if i < 103 then
                    ⟨0,6,4,16,rfl⟩
                  else
                    ⟨0,6,5,15,rfl⟩
              else
                if i < 106 then
                  if i < 105 then
                    ⟨0,6,6,14,rfl⟩
                  else
                    ⟨0,6,7,13,rfl⟩
                else
                  if i < 107 then
                    ⟨0,6,8,12,rfl⟩
                  else
                    ⟨0,6,9,11,rfl⟩
    else
      if i < 162 then
        if i < 135 then
          if i < 121 then
            if i < 114 then
              if i < 111 then
                if i < 109 then
                  ⟨0,6,10,10,rfl⟩
                else
                  if i < 110 then
                    ⟨0,6,11,9,rfl⟩
                  else
                    ⟨0,6,12,8,rfl⟩
              else
                if i < 112 then
                  ⟨0,6,13,7,rfl⟩
                else
                  if i < 113 then
                    ⟨0,6,14,6,rfl⟩
                  else
                    ⟨0,6,15,5,rfl⟩
            else
              if i < 117 then
                if i < 115 then
                  ⟨0,6,16,4,rfl⟩
                else
                  if i < 116 then
                    ⟨0,6,17,3,rfl⟩
                  else
                    ⟨0,7,1,18,rfl⟩
              else
                if i < 119 then
                  if i < 118 then
                    ⟨0,7,2,17,rfl⟩
                  else
                    ⟨0,7,3,16,rfl⟩
                else
                  if i < 120 then
                    ⟨0,7,4,15,rfl⟩
                  else
                    ⟨0,7,5,14,rfl⟩
          else
            if i < 128 then
              if i < 124 then
                if i < 122 then
                  ⟨0,7,6,13,rfl⟩
                else
                  if i < 123 then
                    ⟨0,7,7,12,rfl⟩
                  else
                    ⟨0,7,8,11,rfl⟩
              else
                if i < 126 then
                  if i < 125 then
                    ⟨0,7,9,10,rfl⟩
                  else
                    ⟨0,7,10,9,rfl⟩
                else
                  if i < 127 then
                    ⟨0,7,11,8,rfl⟩
                  else
                    ⟨0,7,12,7,rfl⟩
            else
              if i < 131 then
                if i < 129 then
                  ⟨0,7,13,6,rfl⟩
                else
                  if i < 130 then
                    ⟨0,7,14,5,rfl⟩
                  else
                    ⟨0,7,15,4,rfl⟩
              else
                if i < 133 then
                  if i < 132 then
                    ⟨0,7,16,3,rfl⟩
                  else
                    ⟨0,8,2,16,rfl⟩
                else
                  if i < 134 then
                    ⟨0,8,3,15,rfl⟩
                  else
                    ⟨0,8,4,14,rfl⟩
        else
          if i < 148 then
            if i < 141 then
              if i < 138 then
                if i < 136 then
                  ⟨0,8,5,13,rfl⟩
                else
                  if i < 137 then
                    ⟨0,8,6,12,rfl⟩
                  else
                    ⟨0,8,7,11,rfl⟩
              else
                if i < 139 then
                  ⟨0,8,8,10,rfl⟩
                else
                  if i < 140 then
                    ⟨0,8,9,9,rfl⟩
                  else
                    ⟨0,8,10,8,rfl⟩
            else
              if i < 144 then
                if i < 142 then
                  ⟨0,8,11,7,rfl⟩
                else
                  if i < 143 then
                    ⟨0,8,12,6,rfl⟩
                  else
                    ⟨0,8,13,5,rfl⟩
              else
                if i < 146 then
                  if i < 145 then
                    ⟨0,8,14,4,rfl⟩
                  else
                    ⟨0,8,15,3,rfl⟩
                else
                  if i < 147 then
                    ⟨0,9,1,16,rfl⟩
                  else
                    ⟨0,9,2,15,rfl⟩
          else
            if i < 155 then
              if i < 151 then
                if i < 149 then
                  ⟨0,9,3,14,rfl⟩
                else
                  if i < 150 then
                    ⟨0,9,4,13,rfl⟩
                  else
                    ⟨0,9,5,12,rfl⟩
              else
                if i < 153 then
                  if i < 152 then
                    ⟨0,9,6,11,rfl⟩
                  else
                    ⟨0,9,7,10,rfl⟩
                else
                  if i < 154 then
                    ⟨0,9,8,9,rfl⟩
                  else
                    ⟨0,9,9,8,rfl⟩
            else
              if i < 158 then
                if i < 156 then
                  ⟨0,9,10,7,rfl⟩
                else
                  if i < 157 then
                    ⟨0,9,11,6,rfl⟩
                  else
                    ⟨0,9,12,5,rfl⟩
              else
                if i < 160 then
                  if i < 159 then
                    ⟨0,9,13,4,rfl⟩
                  else
                    ⟨0,9,14,3,rfl⟩
                else
                  if i < 161 then
                    ⟨0,10,2,14,rfl⟩
                  else
                    ⟨0,10,3,13,rfl⟩
      else
        if i < 189 then
          if i < 175 then
            if i < 168 then
              if i < 165 then
                if i < 163 then
                  ⟨0,10,4,12,rfl⟩
                else
                  if i < 164 then
                    ⟨0,10,5,11,rfl⟩
                  else
                    ⟨0,10,6,10,rfl⟩
              else
                if i < 166 then
                  ⟨0,10,7,9,rfl⟩
                else
                  if i < 167 then
                    ⟨0,10,8,8,rfl⟩
                  else
                    ⟨0,10,9,7,rfl⟩
            else
              if i < 171 then
                if i < 169 then
                  ⟨0,10,10,6,rfl⟩
                else
                  if i < 170 then
                    ⟨0,10,11,5,rfl⟩
                  else
                    ⟨0,10,12,4,rfl⟩
              else
                if i < 173 then
                  if i < 172 then
                    ⟨0,10,13,3,rfl⟩
                  else
                    ⟨0,10,14,2,rfl⟩
                else
                  if i < 174 then
                    ⟨0,11,2,13,rfl⟩
                  else
                    ⟨0,11,3,12,rfl⟩
          else
            if i < 182 then
              if i < 178 then
                if i < 176 then
                  ⟨0,11,4,11,rfl⟩
                else
                  if i < 177 then
                    ⟨0,11,5,10,rfl⟩
                  else
                    ⟨0,11,6,9,rfl⟩
              else
                if i < 180 then
                  if i < 179 then
                    ⟨0,11,7,8,rfl⟩
                  else
                    ⟨0,11,8,7,rfl⟩
                else
                  if i < 181 then
                    ⟨0,11,9,6,rfl⟩
                  else
                    ⟨0,11,10,5,rfl⟩
            else
              if i < 185 then
                if i < 183 then
                  ⟨0,11,11,4,rfl⟩
                else
                  if i < 184 then
                    ⟨0,11,12,3,rfl⟩
                  else
                    ⟨0,12,2,12,rfl⟩
              else
                if i < 187 then
                  if i < 186 then
                    ⟨0,12,3,11,rfl⟩
                  else
                    ⟨0,12,4,10,rfl⟩
                else
                  if i < 188 then
                    ⟨0,12,5,9,rfl⟩
                  else
                    ⟨0,12,6,8,rfl⟩
        else
          if i < 203 then
            if i < 196 then
              if i < 192 then
                if i < 190 then
                  ⟨0,12,7,7,rfl⟩
                else
                  if i < 191 then
                    ⟨0,12,8,6,rfl⟩
                  else
                    ⟨0,12,9,5,rfl⟩
              else
                if i < 194 then
                  if i < 193 then
                    ⟨0,12,10,4,rfl⟩
                  else
                    ⟨0,12,11,3,rfl⟩
                else
                  if i < 195 then
                    ⟨0,12,12,2,rfl⟩
                  else
                    ⟨0,13,3,10,rfl⟩
            else
              if i < 199 then
                if i < 197 then
                  ⟨0,13,4,9,rfl⟩
                else
                  if i < 198 then
                    ⟨0,13,5,8,rfl⟩
                  else
                    ⟨0,13,6,7,rfl⟩
              else
                if i < 201 then
                  if i < 200 then
                    ⟨0,13,7,6,rfl⟩
                  else
                    ⟨0,13,8,5,rfl⟩
                else
                  if i < 202 then
                    ⟨0,13,9,4,rfl⟩
                  else
                    ⟨0,13,10,3,rfl⟩
          else
            if i < 210 then
              if i < 206 then
                if i < 204 then
                  ⟨0,14,2,10,rfl⟩
                else
                  if i < 205 then
                    ⟨0,14,3,9,rfl⟩
                  else
                    ⟨0,14,4,8,rfl⟩
              else
                if i < 208 then
                  if i < 207 then
                    ⟨0,14,5,7,rfl⟩
                  else
                    ⟨0,14,6,6,rfl⟩
                else
                  if i < 209 then
                    ⟨0,14,7,5,rfl⟩
                  else
                    ⟨0,14,8,4,rfl⟩
            else
              if i < 213 then
                if i < 211 then
                  ⟨0,14,9,3,rfl⟩
                else
                  if i < 212 then
                    ⟨0,15,3,8,rfl⟩
                  else
                    ⟨0,15,4,7,rfl⟩
              else
                if i < 215 then
                  if i < 214 then
                    ⟨0,15,5,6,rfl⟩
                  else
                    ⟨0,15,6,5,rfl⟩
                else
                  if i < 216 then
                    ⟨0,15,7,4,rfl⟩
                  else
                    ⟨0,15,8,3,rfl⟩
  else
    if i < 325 then
      if i < 271 then
        if i < 244 then
          if i < 230 then
            if i < 223 then
              if i < 220 then
                if i < 218 then
                  ⟨0,16,3,7,rfl⟩
                else
                  if i < 219 then
                    ⟨0,16,4,6,rfl⟩
                  else
                    ⟨0,16,5,5,rfl⟩
              else
                if i < 221 then
                  ⟨0,16,6,4,rfl⟩
                else
                  if i < 222 then
                    ⟨0,16,7,3,rfl⟩
                  else
                    ⟨0,16,8,2,rfl⟩
            else
              if i < 226 then
                if i < 224 then
                  ⟨0,17,3,6,rfl⟩
                else
                  if i < 225 then
                    ⟨0,17,4,5,rfl⟩
                  else
                    ⟨0,17,5,4,rfl⟩
              else
                if i < 228 then
                  if i < 227 then
                    ⟨0,17,6,3,rfl⟩
                  else
                    ⟨0,18,4,4,rfl⟩
                else
                  if i < 229 then
                    ⟨0,18,5,3,rfl⟩
                  else
                    ⟨0,18,6,2,rfl⟩
          else
            if i < 237 then
              if i < 233 then
                if i < 231 then
                  ⟨1,3,1,21,rfl⟩
                else
                  if i < 232 then
                    ⟨1,3,2,20,rfl⟩
                  else
                    ⟨1,3,3,19,rfl⟩
              else
                if i < 235 then
                  if i < 234 then
                    ⟨1,3,4,18,rfl⟩
                  else
                    ⟨1,3,5,17,rfl⟩
                else
                  if i < 236 then
                    ⟨1,3,6,16,rfl⟩
                  else
                    ⟨1,3,7,15,rfl⟩
            else
              if i < 240 then
                if i < 238 then
                  ⟨1,3,8,14,rfl⟩
                else
                  if i < 239 then
                    ⟨1,3,9,13,rfl⟩
                  else
                    ⟨1,3,10,12,rfl⟩
              else
                if i < 242 then
                  if i < 241 then
                    ⟨1,3,11,11,rfl⟩
                  else
                    ⟨1,3,12,10,rfl⟩
                else
                  if i < 243 then
                    ⟨1,3,13,9,rfl⟩
                  else
                    ⟨1,3,14,8,rfl⟩
        else
          if i < 257 then
            if i < 250 then
              if i < 247 then
                if i < 245 then
                  ⟨1,3,15,7,rfl⟩
                else
                  if i < 246 then
                    ⟨1,3,16,6,rfl⟩
                  else
                    ⟨1,3,17,5,rfl⟩
              else
                if i < 248 then
                  ⟨1,3,18,4,rfl⟩
                else
                  if i < 249 then
                    ⟨1,4,2,19,rfl⟩
                  else
                    ⟨1,4,3,18,rfl⟩
            else
              if i < 253 then
                if i < 251 then
                  ⟨1,4,4,17,rfl⟩
                else
                  if i < 252 then
                    ⟨1,4,5,16,rfl⟩
                  else
                    ⟨1,4,6,15,rfl⟩
              else
                if i < 255 then
                  if i < 254 then
                    ⟨1,4,7,14,rfl⟩
                  else
                    ⟨1,4,8,13,rfl⟩
                else
                  if i < 256 then
                    ⟨1,4,9,12,rfl⟩
                  else
                    ⟨1,4,10,11,rfl⟩
          else
            if i < 264 then
              if i < 260 then
                if i < 258 then
                  ⟨1,4,11,10,rfl⟩
                else
                  if i < 259 then
                    ⟨1,4,12,9,rfl⟩
                  else
                    ⟨1,4,13,8,rfl⟩
              else
                if i < 262 then
                  if i < 261 then
                    ⟨1,4,14,7,rfl⟩
                  else
                    ⟨1,4,15,6,rfl⟩
                else
                  if i < 263 then
                    ⟨1,4,16,5,rfl⟩
                  else
                    ⟨1,5,2,18,rfl⟩
            else
              if i < 267 then
                if i < 265 then
                  ⟨1,5,3,17,rfl⟩
                else
                  if i < 266 then
                    ⟨1,5,4,16,rfl⟩
                  else
                    ⟨1,5,5,15,rfl⟩
              else
                if i < 269 then
                  if i < 268 then
                    ⟨1,5,6,14,rfl⟩
                  else
                    ⟨1,5,7,13,rfl⟩
                else
                  if i < 270 then
                    ⟨1,5,8,12,rfl⟩
                  else
                    ⟨1,5,9,11,rfl⟩
      else
        if i < 298 then
          if i < 284 then
            if i < 277 then
              if i < 274 then
                if i < 272 then
                  ⟨1,5,10,10,rfl⟩
                else
                  if i < 273 then
                    ⟨1,5,11,9,rfl⟩
                  else
                    ⟨1,5,12,8,rfl⟩
              else
                if i < 275 then
                  ⟨1,5,13,7,rfl⟩
                else
                  if i < 276 then
                    ⟨1,5,14,6,rfl⟩
                  else
                    ⟨1,5,15,5,rfl⟩
            else
              if i < 280 then
                if i < 278 then
                  ⟨1,5,16,4,rfl⟩
                else
                  if i < 279 then
                    ⟨1,6,2,17,rfl⟩
                  else
                    ⟨1,6,3,16,rfl⟩
              else
                if i < 282 then
                  if i < 281 then
                    ⟨1,6,4,15,rfl⟩
                  else
                    ⟨1,6,5,14,rfl⟩
                else
                  if i < 283 then
                    ⟨1,6,6,13,rfl⟩
                  else
                    ⟨1,6,7,12,rfl⟩
          else
            if i < 291 then
              if i < 287 then
                if i < 285 then
                  ⟨1,6,8,11,rfl⟩
                else
                  if i < 286 then
                    ⟨1,6,9,10,rfl⟩
                  else
                    ⟨1,6,10,9,rfl⟩
              else
                if i < 289 then
                  if i < 288 then
                    ⟨1,6,11,8,rfl⟩
                  else
                    ⟨1,6,12,7,rfl⟩
                else
                  if i < 290 then
                    ⟨1,6,13,6,rfl⟩
                  else
                    ⟨1,6,14,5,rfl⟩
            else
              if i < 294 then
                if i < 292 then
                  ⟨1,6,15,4,rfl⟩
                else
                  if i < 293 then
                    ⟨1,7,3,15,rfl⟩
                  else
                    ⟨1,7,4,14,rfl⟩
              else
                if i < 296 then
                  if i < 295 then
                    ⟨1,7,5,13,rfl⟩
                  else
                    ⟨1,7,6,12,rfl⟩
                else
                  if i < 297 then
                    ⟨1,7,7,11,rfl⟩
                  else
                    ⟨1,7,8,10,rfl⟩
        else
          if i < 311 then
            if i < 304 then
              if i < 301 then
                if i < 299 then
                  ⟨1,7,9,9,rfl⟩
                else
                  if i < 300 then
                    ⟨1,7,10,8,rfl⟩
                  else
                    ⟨1,7,11,7,rfl⟩
              else
                if i < 302 then
                  ⟨1,7,12,6,rfl⟩
                else
                  if i < 303 then
                    ⟨1,7,13,5,rfl⟩
                  else
                    ⟨1,7,14,4,rfl⟩
            else
              if i < 307 then
                if i < 305 then
                  ⟨1,8,2,15,rfl⟩
                else
                  if i < 306 then
                    ⟨1,8,3,14,rfl⟩
                  else
                    ⟨1,8,4,13,rfl⟩
              else
                if i < 309 then
                  if i < 308 then
                    ⟨1,8,5,12,rfl⟩
                  else
                    ⟨1,8,6,11,rfl⟩
                else
                  if i < 310 then
                    ⟨1,8,7,10,rfl⟩
                  else
                    ⟨1,8,8,9,rfl⟩
          else
            if i < 318 then
              if i < 314 then
                if i < 312 then
                  ⟨1,8,9,8,rfl⟩
                else
                  if i < 313 then
                    ⟨1,8,10,7,rfl⟩
                  else
                    ⟨1,8,11,6,rfl⟩
              else
                if i < 316 then
                  if i < 315 then
                    ⟨1,8,12,5,rfl⟩
                  else
                    ⟨1,8,13,4,rfl⟩
                else
                  if i < 317 then
                    ⟨1,9,3,13,rfl⟩
                  else
                    ⟨1,9,4,12,rfl⟩
            else
              if i < 321 then
                if i < 319 then
                  ⟨1,9,5,11,rfl⟩
                else
                  if i < 320 then
                    ⟨1,9,6,10,rfl⟩
                  else
                    ⟨1,9,7,9,rfl⟩
              else
                if i < 323 then
                  if i < 322 then
                    ⟨1,9,8,8,rfl⟩
                  else
                    ⟨1,9,9,7,rfl⟩
                else
                  if i < 324 then
                    ⟨1,9,10,6,rfl⟩
                  else
                    ⟨1,9,11,5,rfl⟩
    else
      if i < 379 then
        if i < 352 then
          if i < 338 then
            if i < 331 then
              if i < 328 then
                if i < 326 then
                  ⟨1,9,12,4,rfl⟩
                else
                  if i < 327 then
                    ⟨1,9,13,3,rfl⟩
                  else
                    ⟨1,10,3,12,rfl⟩
              else
                if i < 329 then
                  ⟨1,10,4,11,rfl⟩
                else
                  if i < 330 then
                    ⟨1,10,5,10,rfl⟩
                  else
                    ⟨1,10,6,9,rfl⟩
            else
              if i < 334 then
                if i < 332 then
                  ⟨1,10,7,8,rfl⟩
                else
                  if i < 333 then
                    ⟨1,10,8,7,rfl⟩
                  else
                    ⟨1,10,9,6,rfl⟩
              else
                if i < 336 then
                  if i < 335 then
                    ⟨1,10,10,5,rfl⟩
                  else
                    ⟨1,10,11,4,rfl⟩
                else
                  if i < 337 then
                    ⟨1,11,3,11,rfl⟩
                  else
                    ⟨1,11,4,10,rfl⟩
          else
            if i < 345 then
              if i < 341 then
                if i < 339 then
                  ⟨1,11,5,9,rfl⟩
                else
                  if i < 340 then
                    ⟨1,11,6,8,rfl⟩
                  else
                    ⟨1,11,7,7,rfl⟩
              else
                if i < 343 then
                  if i < 342 then
                    ⟨1,11,8,6,rfl⟩
                  else
                    ⟨1,11,9,5,rfl⟩
                else
                  if i < 344 then
                    ⟨1,11,10,4,rfl⟩
                  else
                    ⟨1,11,11,3,rfl⟩
            else
              if i < 348 then
                if i < 346 then
                  ⟨1,12,4,9,rfl⟩
                else
                  if i < 347 then
                    ⟨1,12,5,8,rfl⟩
                  else
                    ⟨1,12,6,7,rfl⟩
              else
                if i < 350 then
                  if i < 349 then
                    ⟨1,12,7,6,rfl⟩
                  else
                    ⟨1,12,8,5,rfl⟩
                else
                  if i < 351 then
                    ⟨1,12,9,4,rfl⟩
                  else
                    ⟨1,13,3,9,rfl⟩
        else
          if i < 365 then
            if i < 358 then
              if i < 355 then
                if i < 353 then
                  ⟨1,13,4,8,rfl⟩
                else
                  if i < 354 then
                    ⟨1,13,5,7,rfl⟩
                  else
                    ⟨1,13,6,6,rfl⟩
              else
                if i < 356 then
                  ⟨1,13,7,5,rfl⟩
                else
                  if i < 357 then
                    ⟨1,13,8,4,rfl⟩
                  else
                    ⟨1,14,4,7,rfl⟩
            else
              if i < 361 then
                if i < 359 then
                  ⟨1,14,5,6,rfl⟩
                else
                  if i < 360 then
                    ⟨1,14,6,5,rfl⟩
                  else
                    ⟨1,14,7,4,rfl⟩
              else
                if i < 363 then
                  if i < 362 then
                    ⟨1,15,4,6,rfl⟩
                  else
                    ⟨1,15,5,5,rfl⟩
                else
                  if i < 364 then
                    ⟨1,15,6,4,rfl⟩
                  else
                    ⟨2,5,3,16,rfl⟩
          else
            if i < 372 then
              if i < 368 then
                if i < 366 then
                  ⟨2,5,4,15,rfl⟩
                else
                  if i < 367 then
                    ⟨2,5,5,14,rfl⟩
                  else
                    ⟨2,5,6,13,rfl⟩
              else
                if i < 370 then
                  if i < 369 then
                    ⟨2,5,7,12,rfl⟩
                  else
                    ⟨2,5,8,11,rfl⟩
                else
                  if i < 371 then
                    ⟨2,5,9,10,rfl⟩
                  else
                    ⟨2,5,10,9,rfl⟩
            else
              if i < 375 then
                if i < 373 then
                  ⟨2,5,11,8,rfl⟩
                else
                  if i < 374 then
                    ⟨2,5,12,7,rfl⟩
                  else
                    ⟨2,5,13,6,rfl⟩
              else
                if i < 377 then
                  if i < 376 then
                    ⟨2,5,14,5,rfl⟩
                  else
                    ⟨2,6,4,14,rfl⟩
                else
                  if i < 378 then
                    ⟨2,6,5,13,rfl⟩
                  else
                    ⟨2,6,6,12,rfl⟩
      else
        if i < 406 then
          if i < 392 then
            if i < 385 then
              if i < 382 then
                if i < 380 then
                  ⟨2,6,7,11,rfl⟩
                else
                  if i < 381 then
                    ⟨2,6,8,10,rfl⟩
                  else
                    ⟨2,6,9,9,rfl⟩
              else
                if i < 383 then
                  ⟨2,6,10,8,rfl⟩
                else
                  if i < 384 then
                    ⟨2,6,11,7,rfl⟩
                  else
                    ⟨2,6,12,6,rfl⟩
            else
              if i < 388 then
                if i < 386 then
                  ⟨2,6,13,5,rfl⟩
                else
                  if i < 387 then
                    ⟨2,7,4,13,rfl⟩
                  else
                    ⟨2,7,5,12,rfl⟩
              else
                if i < 390 then
                  if i < 389 then
                    ⟨2,7,6,11,rfl⟩
                  else
                    ⟨2,7,7,10,rfl⟩
                else
                  if i < 391 then
                    ⟨2,7,8,9,rfl⟩
                  else
                    ⟨2,7,9,8,rfl⟩
          else
            if i < 399 then
              if i < 395 then
                if i < 393 then
                  ⟨2,7,10,7,rfl⟩
                else
                  if i < 394 then
                    ⟨2,7,11,6,rfl⟩
                  else
                    ⟨2,7,12,5,rfl⟩
              else
                if i < 397 then
                  if i < 396 then
                    ⟨2,8,4,12,rfl⟩
                  else
                    ⟨2,8,5,11,rfl⟩
                else
                  if i < 398 then
                    ⟨2,8,6,10,rfl⟩
                  else
                    ⟨2,8,7,9,rfl⟩
            else
              if i < 402 then
                if i < 400 then
                  ⟨2,8,8,8,rfl⟩
                else
                  if i < 401 then
                    ⟨2,8,9,7,rfl⟩
                  else
                    ⟨2,8,10,6,rfl⟩
              else
                if i < 404 then
                  if i < 403 then
                    ⟨2,8,11,5,rfl⟩
                  else
                    ⟨2,8,12,4,rfl⟩
                else
                  if i < 405 then
                    ⟨2,9,4,11,rfl⟩
                  else
                    ⟨2,9,5,10,rfl⟩
        else
          if i < 420 then
            if i < 413 then
              if i < 409 then
                if i < 407 then
                  ⟨2,9,6,9,rfl⟩
                else
                  if i < 408 then
                    ⟨2,9,7,8,rfl⟩
                  else
                    ⟨2,9,8,7,rfl⟩
              else
                if i < 411 then
                  if i < 410 then
                    ⟨2,9,9,6,rfl⟩
                  else
                    ⟨2,9,10,5,rfl⟩
                else
                  if i < 412 then
                    ⟨2,10,4,10,rfl⟩
                  else
                    ⟨2,10,5,9,rfl⟩
            else
              if i < 416 then
                if i < 414 then
                  ⟨2,10,6,8,rfl⟩
                else
                  if i < 415 then
                    ⟨2,10,7,7,rfl⟩
                  else
                    ⟨2,10,8,6,rfl⟩
              else
                if i < 418 then
                  if i < 417 then
                    ⟨2,10,9,5,rfl⟩
                  else
                    ⟨2,10,10,4,rfl⟩
                else
                  if i < 419 then
                    ⟨2,11,5,8,rfl⟩
                  else
                    ⟨2,11,6,7,rfl⟩
          else
            if i < 427 then
              if i < 423 then
                if i < 421 then
                  ⟨2,11,7,6,rfl⟩
                else
                  if i < 422 then
                    ⟨2,11,8,5,rfl⟩
                  else
                    ⟨2,12,4,8,rfl⟩
              else
                if i < 425 then
                  if i < 424 then
                    ⟨2,12,5,7,rfl⟩
                  else
                    ⟨2,12,6,6,rfl⟩
                else
                  if i < 426 then
                    ⟨2,12,7,5,rfl⟩
                  else
                    ⟨3,7,6,10,rfl⟩
            else
              if i < 430 then
                if i < 428 then
                  ⟨3,7,7,9,rfl⟩
                else
                  if i < 429 then
                    ⟨3,7,8,8,rfl⟩
                  else
                    ⟨3,7,9,7,rfl⟩
              else
                if i < 432 then
                  if i < 431 then
                    ⟨3,7,10,6,rfl⟩
                  else
                    ⟨3,7,11,5,rfl⟩
                else
                  if i < 433 then
                    ⟨3,8,6,9,rfl⟩
                  else
                    ⟨3,8,7,8,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 20 then
    if a < 16 then
      if a < 14 then
        0x0
      else
        if a < 15 then
          if b < 6 then
            if b < 3 then
              if b < 1 then
                if c < 12 then
                  0x0
                else
                  0x35ac6640199119fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if b < 2 then
                  if c < 10 then
                    if c < 9 then
                      0x0
                    else
                      0xa8c8231c75d014e8a849a5e248636101ec62ac58c93d8829b06736f38c292a574de67c05a4f4e60b724eacdc5b10dbb62585b6b675f7a722f622862315ae526311599ad78ac03a1b7dca6744317c0f86af0388cc86e6ca0d722c7f118ecbb4de420c702c4dc147251d817ccf173e25b97829cca523136ecae5809884c5db7f7ac4389a467213bb1581cf0d611c72eee1e4cdc4a3a60d7a1bd9783c290c9b998b70fae8bb3c0f7ba2c3099fe7937b9f3e7b1993c2b00dea9d64ac300d4bb3be216036eebcfd82682498ab288945bc8d50ad1d4f05779cad9e2269979a587b4969eb2b3e4edc4637d1173a98a49335e4d72578c1a4a9b644e64ceaa0c49013050642763702f862e037cde0f93da3230a0d73e8be5523ceefb8348424b1074d4229261cfb99648a664deea1eda080da230e480057554e86bc8f9fb7d32b0b3c9c6ecc62edb3d49
                  else
                    if c < 11 then
                      0x7d018fcce445bf34dbb6965aa63e436a5165448d61bd5c1cc6094e7cac4309712f61d56e6eceafa41b142d36a6077e904f5d816b0b121b059600fe329b275fc77bf7ab64ef95c927601c2d60b9670a274a58233151a29ac9c466248bdbcd2749572a0164510520788fd382f6337759a80b67aca34c0d765acbcf225d7f107988c4191662c611e07a6432296e0c589004e8ddb6a775555601f916e42aa82014bdf196651308e2da03bfcd2909843604960d5864d0c6dde5b09ba7a9fc586f4b41520e79372b6e66109ea084262add3264e5d24234516e9315d328db842c6331b985386e9296359670fe2d849b8ce59651769538e0323ba671cb1c19c2127add68ca633094e30fb639ad7855109a39b0de94b62a2b63328d797abc81e647263a9652939508351e5ba57153655149589fb722200f731a387474d1fdec293be6a05b2e4e5777de8
                    else
                      0x4929aa4a51dadaac44c0def91f99775781645138adc6ec130f360fd7c8983bb794a0c1784b7c5d197d669332b881297501536d05c7976876fcb00283f0faf9463a045b566b5e96e53f91a84a07c68b551aa836cdd665447485c65f11b536f0aa724eed546be869c8e78b7dd9d06012379e4be81ddf9c781048b4e1f0f90a6f671156b5d14b3e246ee86d622aed116edb3738dc95532c0aadbbb69476c04cdcae93fc469612c5a74c6a38b8d96b7901b6612cae67bd8ba2a5ee01cd6d7965fd6ed2ed5e6b64968d1b93e6a0280ec4fb88f7da3b61a046fbd634f66f1e25853b35f3ab4a2eba2517376a4197c579c5987601b69e6f352c5049abbc4cb5505db538c3609dc625dcf88aec447cb50ed0754198ef2b1e52b0da75e07cb1fa4dacfab79de0b939b91f14820854f7c04d8b62b6dbb6b86690c51643d63509bc7254a4d1957c1d6379e
                else
                  if c < 5 then
                    if c < 2 then
                      if c < 1 then
                        0xdf3687ce98b819d70c3a317762e0e43c09d14e8244b289073d965c231765d7588f97a6bca22c07dc9a66db81b65d237751d0ae69408b50d783a74544303489ba8bf4be94870907909f78d5dc644139de45ab74d09d1e6f33402ca07ee52a1ae1a5de99a2beb5d7492da4cea4f062d18314e8c73d968ba26fb6b99e8c6d6181a0b616e1f9f043ca9ebc5e544884144e67d6757cb6d404bd5898f0d4547c56e3110271b1cc4331d8b7717c0105655a6405c0c325fad4f8fad1ae114718b8efc12f67aa070f90ad705784bcfb1599973516b67a2e59a5263e69e891654067f884dbd784c795ec9c3076597b3e3689eb1c55d443ee0c7cd2636837a5c933821280c9373b249ae21dee28769dc6389ee78d94b187b197b0c94903681a6b975c6ef0346f3d71d5a4d46fbdaf8028f89102d88ebbb3075a93ba75578716351611c2b01f147f1ee97ca
                      else
                        0xb035e58139316f82d93a856f1dd20ff011b89d6b1bbf06ed381e062f98ecd8b3451c61a864920a65780be6f9957cab081ccb2808f0abd666012eddf53221a28a44e61c352948f5c1a7696e03c06fd30c2ab3a892c52ebbdeec8d778985e8aa0a73beba062577df3130aae7e2a895a750dce5a6eb4c3263f54e3aa9a491d06ce70bb1e5f9a4d332c1dedfcc8a70c78a320007e75a83f9939c5eba05cf5bc1862b5889421e115ee04f2456d83e94b20a7991672afba6d9a6a4a7450c2036807a42b0fcee34a2b0719d1f47413cceb0d27c9c5bde5cbb0ea1624f8dfce1f9ca3962c4906090ca7e706a334dc0eba4128e9cdefa62c8a8acb3aa37340b1b01d91e7f8cbb24c1eed7212652b507a9d618c14e03ca0701d9e2a701d58f5d1bd2b6eca290e6fbdc949441a1bb81068bcda4774447b70b0eafe69b2f47972e6b151b13cb194492cc151
                    else
                      if c < 3 then
                        0x6b6753e5e7a2e53b61a2d320b170311c20aa3701f982ec3806082471aa65c5ff2b949becea72e3820e617ac324c65b42456731c81270c7c0d64a3a64c47f1db0c3c38b230b28b491f06640b7ce360da2e27f421cae2d34bc68c3ca2830532ed855a32ed0898ba48536d28db2cb98c9dcae0c291151c03099156c88f3c1154613b9f1f339bd8978857248b354633e9b231bceecce9bd8ec582e02c5659cf6c144614085f13944cb55a8a5ceb26c951710b3470a1d5ae02eb752c2398581074c66f363121884e5665abc399b565782e50dc7449c068787c730c671a306169340842d0964cdbb9d4854fa4e4d490e952ca90866fc0f566e63261512249dbdab41bcb10259d61be52a78dbb75b94edcba3aa76477b4c49c76a90fe578f6ddce596d9f2921aca047215f4c1884e14563068def1cf55f7cb7ee282f0906b5f9c120b992bac9822d04
                      else
                        if c < 4 then
                          0xa6159b4090907537267d73e2f08d9d1790dd0c9e863b64afd5fe1f41fd07716242ede00c2c335a4038183c4160782848dc3a540692af8ad676461671f3bb4768e6f705d0515a90d8c5a5511283a50ae83c1f01273d83ea64eda1aac8a51fc8e66f0ea2c360324d15511256910517e4b7b9a6432be3cf5913838cb0029c2946927659c9737e6e55b2e8d3eb0e2e35acaab0ee6d11d2f23b01f1147e6d54652aa305d5c078e940e58d2533c39fc34a3638a656f7716920d46862cae15e8b3ec7f5cfa7a4f20b4fe2b61c04884b3e75c0eefe4599201fde708595bcf4021cebcb82b6867d419f61c38f3cdb3cca384e62e1311da922e67761b62cd7396689cec8e20cb240725f5f2855b8c7aae9e0391fb78436ee4089326bd4942e8070e1d97f186de567e14ed572ebde1e40ac883abac14c77968071b9ad85b058abc0583c95324a96bc1db69
                        else
                          0xe2fe2b86ada965aa0c1d10d9bf306811a46061fbab555ef70040b918266fedc2bcd0c2d7512ab653a45adf0880cd58ec12caf2e1d8cbec6e85784c7b6d674b4e70bc37c60dc1fa34424eaa74ce9565829ff1daa86d046d425a431e812a0b414c893a6d1018b1568b3b142e22c44d5450a84264739f8b24e57d31de113c36b243fa6e0222b9f5c62c19cf1ef04e86f30fbdf9403248161cdb55303d44becb623182aba2401faeb9c46e86029ed4f82365ea7e700704e607bef6a9a40d2d3db4ad3d235b060633be1841551e8c6cf737daad8b70f989bd0abc5babb230fb0f7f6b6f8aa60ac403cf907cc397ceaace4c545110cf43be24385ecb3f1b247e9e21723412d66edfa8280f04b2c216e327a42345bb0022d341492387471d6b084b66d39ea11e4321fa13a4c80bcec1a84264342b8fbae8d026aa98171a74a2a16ce02d2a4482779b5
                  else
                    if c < 8 then
                      if c < 6 then
                        0x220e5ed249a4eef2d261cacd7c281616e53041acec37b9af7923b14e327c557da0b772ce3efa6d510d56e6a36269978362d86cf1c8b60fcbccc59ef4d1ee802b1333310e2781ab6313479e3479f3e57c6673c383b40087cb287aa5a08db390777f164a5669e49294d5aba037dbb17211d7a3e32e036906681942f801d9d7dd41f32c79668555527005b385c8a1d107265212c8d637c1023e8a695256a6a49840b29fb550b3601b9293a442815b82703c9fce809fbdde847e7d9058a5dca1c9a5c83a80d031af4e6a128861f688316e2dc9942df7dc18679eae4c0c65d69baccc384ba9dfbd4ecec81616127e76778ef434d20501d20a95b31fdb356b7737234d4b110cb389eb274e2ce70ba0da6b6ad725bac88385aafb4afafa6cb583ba5a9ecad75674c3d1054e8512ca0a667a9d0e30693a302d34540e9d17327e33150a8b21a9ccc1052
                      else
                        if c < 7 then
                          0xadb5bcc7888f170b16585461142e6cbeb888f327203498070b094925f74ce2929377c48a7b272b742180aecb4f4271955a3c07aa950174bb80bca3410960da6a6d6a00234416a57203ab09d2bd8a9681b22d532be4f0b8abbf37ac1737c77ce53623489f99fc93c9d42b1650c788b5c1a9dfbf0b375ccf043dc1497b9b78c2aba3bd9be0c1364eee44d330fa465ba0fa9869d9a11983d0ee2673a4417485b21b75f1c1eda14ce3561ade4be2fd02113895cfb5822f2a64d5924e323ed54848030e67a1eb691dee03ec7061896daca8b966cd100bdf208cd66a60ba3193f84afb416254853ae41bb222b0cf0824ba98afea4bdfbac6e98db024377b6b1b72666ac412be956ac3235e9ab58b8062e3e0e9747e5996dadc4c6a4919e0158609ed941ae35505936daa2615c0d25431e4b5d17ca67862b0487023b06a692b2ac45323ab846cd0553
                        else
                          0x58c8fb21c2a7428dd960d2955b980982de97b498ca9f3b62066a547bb848f0dc71ed35f6195c0cb4695325ce340b7aefa18743264e16d84af5cdc5ef8833916c063412babb7c25ccd6048b52c355aee8b23a329e84346c3f2b111e6eb177274c113566b06addc4d24740f3670abae892dc60cb24df83c3ee014ac492917c27125478a42cb35c624d5447e8176234cac5f2298934cb040bacfb9b2595c6a984b88d9a7e32b87569af4605ce0c22e52869b1917452a54e65312467ac7828c9b0fc0fa6822018dca0cebc47bd0edc6b174607c8c7cc470f9236b61c2f12bbd39f8c62cc8db2d6d6ea5b2d6e6c08c6761875402789d2f76a70d62224e7b40cb610a19975b81a60e229b9e80238d5bbb5bb098a6e37576ec55bbaa766c893e11c83a42f62c9711c7154aa0c02826a6c41b4876839529e23a0d920b5c03b8e228c3875c65c2a0f5d8
                    else
                      if c < 9 then
                        0xa342a93a4be477a71d80dbe4e4e8697e95e15ab20e2579a7b5ef192bac02599d6a25f30859c71ed5675b3b692ca21939534adbecb0ed13ca88ad949d75e36d1b823a9b60d3d36063d5f7176ed4161d33e34e6a8ab442d96a5de2c56cd564ab8a634063d270ca65fdcb68a7807ee0a301090115e90478c9267056500b1a3af38c2c694a72b8a6763ec124e126829706157e33e93a3c892b0728eba886483eeb15e2c3709973e6b2b73e8eea1695aac8a89381578f52828757cb85f0bb8f49cd28b5d542e06e10652d4c3a3108739e4965e1e804fe3364855ef2badccc27f6f2a765327ea5cf17ed7628630c8ed046ca39e25ddfdfb180cb28117e67037ed414de74729642a077400791b2a02b247307883682bc1351565fab9f02a6d806914568bb330c856139b6b241b0217a26c3bad9334e9173876d00c6eb7d830cc7d4deab5fed9b61a66
                      else
                        if c < 10 then
                          0x49c8ce4bb95ce0042fb8a1f1ec9f242ef8e37575e3c2da15d058d93750186b4b0334486f7b840c6ad93a534b295a9cb06c83bcb6d4c9c6235985b326050e552b6dc40404592e48f27270622fc14a93b03060114bcb4e93472da14aae6a3007d75e2434b007ea49b105685e770577c1f0f0122b494d9673db8ebcb00efd3aaa75de6ed56e8977a4a3c492a490b0c6609669d05656ed81443c5c6895559c73c86abed3b537835532a84604f43032c7106849c9c9b07df9a31e68bb6da7d74ec9d8236c74c2849199f887ef1d88266f30f2050372cc21cb4f3c7bcd4ea5605dbd7965013899c23932930494238c9b4c9ad56c08366452f3277f2dc541142e035c0aaf09b347f2477ed12deac36fb30ad066a4327a2ed4ceae8e50b6db52ac78cd7318f0b7c264afee285fa9a8c82c92e11917edaed54cc91071ab7d157f35db41525e891b5f5e7
                        else
                          0xf02c1a7da8181694ec6c6a776110b10608636523b019098144e21ee51586055b2cba9d3cdce38ee8ad9dcb26d9d5488a713a01701679790a4be8c5310f8ad3c5faba83b581d82a8c41012bebc3dd0b5f2c2667f924e6eb33368b91ec2ac06372c9dd5b10f86db637941140a6e250b6bd0127e0586c68db606732548cf235d68b73dafd028cb0ad94b995a29dd27fa70c714b1b0741da987b9cbe52f99453b8de4935558686358c3c2fc7a36d14d32bab2f958846d9cea8edca4d2cc9279cd9ae96568be201d6979031df7e61139e11e19c9410c3782cd4fca1bcda64bac0a54c9c7df79354ea796a28b3e836116e702ca559282580b88774667439a6e99efae103a954abd6cd7f1d16c25c39374e421bb77a790d849cb3cb05d00a9b64687ad6ec83b3bc41a12ac8d18bc8373909c244f03b3512a1c069f0afb3d8a9ad2dce723aa4bca2b17
            else
              if b < 4 then
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0x8239921da4ae82d1d579192f3d6eb80e7eab36a5740e146760d5088dc25a7caa85da080034c1dd49bccebcde9f83856fe822d94c3c88a5c051410b13807c7c0061f6ec3c8af0e6aec70dcd67665857c7bb0ad0adc567abe56bd3f059d20836703ce4d58b56dc95cc0349df0eb0accfe41a82978c6bdd940c8963b941452ccd84503fbb5cb73961230b5301fce6b862c8ac2af9a0e91b8147bc5b81c7e5489f9fc5f9db576518890facc49cd843f144cc0c99c010ef7bfb8f77cbeb86b620fde56660b9e79ba602ccd0a08b6dcf17c6e4da8da2a09c36e6e3109f2d594cd264464fbe3ed89b6d42cb8db2529dd85699187b3486d14a51691b173a1d2fb934d6cb064865ee36db27722fbe14e30deb3a246e3e068c3e5629af93a10fa41336a87ce08a4b69a3f29ae7679b69e3e0fd98b97779569aabe81c81c0f6429223c116d59f0fad12b4d
                    else
                      0xd313c7a829a4d6f5d1c53bac2c919268706a9decd2a62ad91ee79b7dd179c99c54c498f3a62ac4ed534ab668c9da479f52b377ed98eabf62030ce678b25278ec8c81c45e0c184a8339344c51c3ded18bfb0f15952bb2f0bef7f998134c71116049200dd94336bc669804669be2b8459e542f768e0be600f5d7c435e38d2eb21d12447aef87458356e5cca539b52a9972945c04817e06b341e268becaddce9deda2d5a213198c1dafa4c7ad055627810b53b26a6f49c9f6ef77a026d9f9be302e2ece8a9992f688f98a5959c5a364f07f11e5eb476175101eddc8712ac85bee6727182a13dc1c54750b558aeb70c1d99870d419509aa2d130624d02864955062621e891a96b192130cd6b7bd43ad4a93a7a97651b203368a2e444522f083035fac9be4e5f1028536064c4390ac4f6a324fd20aee07637be786db5e000541eade0e14f127085e
                  else
                    if c < 3 then
                      0xdb5b26c9a06b28d2212262952cab0f13213c04300d82adc289301f5b0a03ef40023d826216773980554055953c076868a6677bd5648f20e06344348f22d8a38aa3132b72d9e2864c47ba933d59accdfb24c76886d3bbaa3bbd99782a4f1ed6f64675019737ea07ab292b2adb69daa034c2c3de37ac1253f8dc67837b6827488201277437e26aadaf48edc281603f7e5679f39214b23784e2a44f07576d7abca901748569c2c241856228cac89b3cbfc2fc3adf2a6f8e1e2ab632b1c3cb91977b0cf3755eaa8201e4053a3156f2edfce5f06d00200d3b2169e704af2492ed97b7312d6b88b3b76647b1ab9dc90c993017e2a53ab807956f97647f7ec4aef37ac24edb0535a860a301938f251d5c8be56c04d61edf59d6f31b2dc9ad272bb63a874b5cdcd9d30cd579c5dbb28f365556dd1d55d500373fb61e1caef985cada64e5b5c025094a4
                    else
                      if c < 4 then
                        0x2b5ace1d8962926ceeb8a2dc9873cab190e1d6ebb8ddf533c6189e8460a8718df974d164ee806770aef0691ec94f12d9453e6226f8a89ad2e96b8b4df0cea4447a4c2383fc7186babaea151ee1e50017f4d3bb7c765262aa80e1c39f371558a4143e5d7ee8898f8e2ac216c45a7029db77d85b5688b1a325e9dd6596276f44360a698ea4106a6495b3ad3776d0b4f8d824c3701d6075e48147dcc05870fbdb9c694a9ee62e261449705b88543e4e5de901a4b814039b8c949c86f1f91c6651792adbac2caca53ab6e2988225ab3416b1da184b73ea5cf52cda3b758960c184bf0a6cb3c2483a978f250ba3a20a58746f0210df94dae0f297c99d83299d57a6acca7bcf9075bcd370bc4868499678e19eaf9443e52291aa24f4320ad6d41896eac669391d2a12251c174eebdc588724015132acf4c80274437aad933efeb45b40bca5705bead
                      else
                        0xe2653bd9871e7b2945a032e1564d05ead8b5849942914822cd4ee79ca9e8452c10b9c8b2301072ce93927ea86cde964acd7caca6fe03e5f8f15d8ce8e743e152818a85f5fbb16b246e88c1b4c31f2a1dced6d81789240f0a85f41d2795d47b6fc50dad386a348fad73c2fb55c1ea84b21bc1e2b49e1d52b3005db945b314340be6afa988a7a8e7aee5f9dc544e10f70e4ed7c85fbdfc0ce6cf1961e402a908c9559e818d19a2089421a96c7d2bc4ed317370b08106cf0a5fc62c2b1b2270be13e5cd0a5403a675c619671d2c91c45893acd59fc5efd395c38a593aa85a2f261ef3e04ccfc5a18fe5fc51e750930977a5790490b54051e1a9f53dc4ee85e14b892ad64baa3c9f61f78880b6b9bb227dc688b02d96b88d795eac4658a1c5eb34db5c853838ecac58947479e871a7854d63c92b96ade3004c2f423bb7ec482f41e8499e320724a
                else
                  if c < 7 then
                    if c < 6 then
                      0xf3952bd4c7cca8c5535182e005f8d7cf4170da034bbe10288035e42b5afa7480731aead396faf17f439faa114b686c187b8887c8c8a009db5e8ca0670cf8dd6e2ea0095a1d4e7c8c4dd43450cc6e9772cdde35ac00d02e7687eeef6e8454d100be9a8e2ace426c2854ea4363cfbd96193ee6a3a6a19513d7c9c58fd9adc3a365020e1aa3161aeb284cbc40d690d2e5498a75dd25b42fcd176ed435ada62474b07c68c9e455413bcdc73c117e6847a2e1b8e6daaebbce5205ab213ce743671035d77342cc5673e450931baa547b0da62f7e8f8a4aef94f369188659ad9b021e6791a189118404cab9652dba6caf8e42fb9491ed73b5f06099baceb5e28761c69c18a99c29da094dd5298a24447a89b75c62e7c09608a8861c418ac8c94750c7afb05da206717a0c70baf24e75561629a2f9f53914f0cc27ab4ad7122a7ac07740725913de66f
                    else
                      0x6f0df1795bac45ee5e443cb9c1485d421ac90d15c5d110d3cc2a87e72cf206e434068b9bba8ddedd347162fdf766342342f09d3ebf2bc2bddf311898366efa7ddccff1299c79b30a70374f0a8aede658f5b5e6710b913be8d7ad137b9cf0cc20a1037381a085ced31a6600e63999b7a593d8201059a92ce4166641373c5230828a72b1e9f270922e268baabb21345a4090a464d4110f0f03af04f9f335acd584dd66c084da1634f349e200089bac0c85f630f0304b4ab53475ec80c6c65ca549489e184edb42839206617838ea7386a46b1624697322684f8725ee096be9cade1b1d6d1ed701d64e1035267b3121642cda1303b386e0a0fc086f460aa49bb44552d5b4c2d3938eef9fb19428b6d17d790530950123c2a33df50552eccc2270f810c448c9cd6c382de6a1ac8404f8248170b6d1dc06078cb290e0d72b731965625457b79a549
                  else
                    if c < 8 then
                      0x3cf53764ebdbc53162d790ce4ac76e0a31020161d6098ddfcadbc229475ba86a2e48162c33ce2ac6a2fb0a6135c4e2d48f7b6c55081b42909aac078a819c364e4c6a48d07831cc8ba87389c8220fef86f37817cc168e20f0d572943f2851c5ed807d0b74b696496ae681a7f3471ace9e104fa97597326d82138dae5bba7a3046a5866bc27041abb397b5427d992cc4458256e0d006df01e7c0e499c9b9abbb5a3c13331d1475bc42466a614c046da43a291f021e0e154382b72d056422d960a3367a4a541afc0d073580cc74b5d89d4cbac7b3bd599b19f594a3a12b40f36177a9959879c1f935463c454d77509304fa5a7ea3e3a1c05c7a88bef451e2f4065f605be814b4ce9e5b1ef876d2f7c344e5ca60b2b55a074d6629eb792c2736b528296a869cd93912594aa54f0310fedeaf828180fce0dc598366656e140d469327575829e9956
                    else
                      if c < 9 then
                        0x5292e47699dca2299093b29ad069464459f9b0f7915805e5042ef2735c581722a8801df391d4c6067a02d7a5855c2e6f6045f9d5888ce40cc7791257c8ebac576e13908a6a90b3ec9843f65d856e1ec9d6f399a0f0e31723922d43c7e207cae6a5dbfb2f332536bed0c347f26380e9cb1f2bc807187291d05ef0621d163b19d585be75ca384b182b893061fdf77700eab9c85b709b02134ec8e781478b4ad079f152c9c02a85a521f11b68bde9537e4ddf7f2711b2ae6b5c3b9d9694c3d3404d6d3be1e115c0e558bc13b2126f4a6926bdf6bb5629201903848ca0bded2f1ee6dddfaadd47c6db6b34f23257e2579863cf7aa94ada705d2beef32b50946011509123161b1d5aa824798263bf18e8b92ac91280b8a1138fad1404db21054cc64273c2ca5183836a5124933961037d054b2a6a3b026918e31dabbcd372e509ca30c79b9de3e8c
                      else
                        0x1f278f2610e8073f2b631b67ede649cdb5d477b3cb6e20510a6287d6c0223384ee62a8bbed3fb8fb246a88e00825c6b1e0c02ba77c73a25392ab715dd2a07baa012eeedd0972ae9db67fbd8379d34e02a80a1bbb92aa3230aab7d046aa4926c61d845824a0ff292603ef25434c1f6a59d10d0636a2e77ebdd21b00a85dad58f394522f62dfc860bab81d4a72a2adde61a7f31de72ac6cda9fa441ee002c03a1a7aa68b21ad665999a841d1b7a13ed419d5ab53a00fb1a0470c10d55d82788fc54c4d87753888f7e6b6a322590ee20e941c08e46b51af9e56b60b04c7c2d566cb50ef776be7cc7b967ccab206e367b4405c8fb26ba48f312c609a93b039519f11ac73a6e083249cca00d4c0722dd3c1d7cc1236925a1016c50a2bfb4577c4ecaa073577163238a85dee11d6f9f119baa997a8466428ebca515985293af2fa39304c7b0b79c6
              else
                if b < 5 then
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0xa9ec0cd80b04ed69689265f167552de767047fab76a00c83a1258b0ad0496de1ca0616cff2d04a1673c38ef24026174ee91e9c3a48ded85c2e033c6093b3951e17717d4e6e99fb8fbc8e921f7aa87e04367136313eec3a7618bb5a0892d2f9168c865e2dfeaf7fcbf81e7cef8d857a1b2f232878fa35f4f1d2739badd711dcd61d7dd0361ee8b9ad84ee043cc5d0be001a171fb510ca62e829c00c657d476d2d26863d17987f15b3162b1c97576f25b4dd8c9e28bca990733c9b6d92aab4c659ea53f543a940c196e79474d396d1b8b158f4a5fe64ab796de25ccd577714024d118b34273de8b4c501c488778c75657ad68a9ac42af4cfc2ee5459e62b2a3a505ba14cb8d1024ba2e483eb42ecabcce1ed019895eb7b0e6106b1d6eb83001aee2ce41ccb3b5c38973be8cc4a16835953b05572369a4b96199dfebaa9e05bf350978a87c75c7
                      else
                        0xe4e88702991750766333481022ade43a830475e6971f6d4fab3d82938aed7b36155acd9baba7164eb75cb1969330a7da0272ca746ddc901c413a22927f904109179adde878acc2dc37b19e2d8250ba90dfda649205e0062c9eb1ca6b9485ebe4794665e53253e82db58e871ccefc14568922dc8b6f63691fe7965b03c5ce1b42084e9c10332f086d2a5aeb08c91f7e61e7992eed94c1c0401c69f1a14466e6a38def7cae864e8513d48f24e8e73a7d535a494b7b7a1ecfc1f9736321c4f14e0000c458d806782ac86299f632d40275b74179e63698056a1e314c704506ae2f8f2402df1f5042901a699de16db5c9a2d16dd48bdf036f31124eda824acaf15766b6ba8432afb277250fb510c01147c9ae583c77df1415ac85054acb0252a37c293ee7db0c6202e20e481ccae06737a9d90dddf1ad10d3995dc0fed4840dc5e54c7ab86018bdb
                    else
                      if c < 3 then
                        0xb5dcab9e3eec7480e70e9cb0d990508f9c9422b60686ca739fc0e301aa05030dc45c7523c290017d4bf704d19bc2d2884560931c042f4cc0eba934b3ef2276de075675b107516e9bd0f3f88cc6d812d3323a4541321aeb9b88b4b22b11386eef8d800055aa329bcac97701d702c85707129c39330cf34bfb053522be247151b20b983778398be32f851a671eb2867254a5cbdb4b91caf33c578b48528e104582d87ad91d39aa0a30b1eeca6629585557e12b48bbc1aeef79c22aa68395b0e34817ca239b4a994ceb42e2e89915a548ec22692e2d5b2aed492d8dd43a736fe89a83ce5bab59e03ad2fc88049120162c111b00db5f39fcb5af38aeed1769dbe10208443fcc733023613cb1faaa31c93197a979d01dba2bc66dac59960ae33ecd37e292816995e0ddd0d6962083edbabca231674f5a5b8040d3e387258c748588e9d09618541d1
                      else
                        0x676061ce87b89cd207226d63165d36d82c1a4e4e71042e2695272f5de2b675de4f72daca560531d7c79c5e2ce88611cbd270b3773a895911056834d212e11e8a5143a87d68a0deb6082bb09e0d80205b8957179b9392ae5f6a297786211c18a292549a30dd38895ba0ed84f84b4bd25510871447f48d855f83977b599ee0d41e69e350516daef27b9c6f304afa268c9c6866df20f94c3c05dc5a149811c1472ed1a450e853e88763b71d37a0429aaef8d13f9643c0154d40d96a516cea6f2d3cb5f1afa2003965ab85a792b8359964124b0a7c687a1168c982fb475259c831293c0a3e8bae13aa5031dae93ce2ac50ece49377a94e838b8e43d22092b334b76718a124fdd8e6c27b2ccc158807e7b59106bedee24f82efc20cdbe84038135a76eda69c92ab7aa2be28ef7249730c0badd1300f824b3a188e1dbda0dac21ea9b49ba671a803b
                  else
                    if c < 6 then
                      if c < 5 then
                        0x8fb66e40f8343931e382235738b80ae65a81b41ea145c3a84d5f0e6567f7dc5134411652c97075d329cef14e0627c12b7b174074c091bb05e6b068c8209291d98d96d7b0dfdf6dd339ca24cfb2a37e843884be74d3884a00b6f6218e42d422bccaa6dc6ca44b0a402b9160759c420567b9598119d1afca249370513ab53cb4d307aacf355c820bc184ae326ad696bb68491f1c8f59f7c0d9efad53019dce46092777744aaa28f9754486bc091c6051b66591b16c2c223084c0a83b91361925da53c5d018d91c812761e1d521b9a67ae72bcb9550a738912e0ec8c9974df7583d24cdc7d6d8de066172c1f2e8926d9557eb425ae8d1ac407314bcc883153daf873ae43f2877b56e89ec2215bd0bdc312db7a361c374eb21c792738acaba3745ee8acd57e65ceb154c5bad7c235e5298597d336c026f4d507c8ea46ee1e0b520515fe22570c66
                      else
                        0x8f57ba49c36d711a389d85337b298106bee7f0d77ab612ca8f04b21f26c180871f6e075994b9601485fb00594e3b1e78c95244bab21800e2284b1563b1c03b27bc6df2d87542169bd9b64e89a49ee727f84177e146edf71fb1b3dce459ab7523a6191496334c80520330f4887e465bc44895ec949c19b5f25b7202331665ce505ba0ce882a74867d60f009d5aba90cee2a5b2868844716bd5cb0199fed056deaea29e08b6f66a1d1f135950b9215682ac0e153df20143a48dddc3592b8ef7a173e92cd9d65525fa88c6b5b8476290258bc25df7472c5321c423b1457249cca52e1411ccb6ebeb69d7336100ee8040ae49fa16005fd5be87c9fadf6c290e403e8bd52a10404213393e5481eb188ea0814906c722b2247130137750f805a93a0719dc4955622f60c85e5382122b6ea01cc184bbf400f0434d5aaed52e570311329eb41f249868
                    else
                      if c < 7 then
                        0xb344c9c3af1e53570e2d6c46ccce79252bdfd802e70716370ac7d36c70c5550e97e821c133ca4186c2daa00f1f02e85e387b8f614ae6330614e3056b340cf675be38c3b52f1d83da47b8f90df494e17dbb4703a712848c83b370408f1eb5ee24a9d64244c32c5ca5c49275898a4282f2000a83b9a0f2b204186625e21a0bac38aa8f8be2a5a4a0b6a0d2a2822c3429d0cbc13191ee908d0186c2da655b9c2a99d6f955dc1d9744c656741a59454bb5c990b58494024117f3781d9c53d8359c4cc4e28f7f232976458b99553c8c61c4155b66c0f5f3b07d6914e141399b34446a91bb7816a871466c2ba3b6c813f147e6111b245f498b3f465393cce0c2f5a57e3ed15f7a2f47beb1e74b3a5a7c0be5e56179de56d803203f65aa08268cb68db7c64686e50dce2ca708270372ba91696784db2d52d61a9d16783de0b86ad82e3089da9685b1e
                      else
                        if c < 8 then
                          0x63c976f926b66ce90588cabdf27154922209c968df6c0d7e7bf7df38140b2919a967328cb0366434001621b169def22a07b82f91732d5c762b9349f0bb0160eb801cb117d619a9cc27b7a223ace46a8ce8f1929cee6f1085ee81fd6d3109dca4f7a0da57d4696401318c6f95b88b289cc511e7650153940c86ef042b5bc73ac055bf2cc8a7243c9529914212dfbd95405ccbc9cd539f6d65c87a897b1d34730d29a6199e3da71c9685d7c73b2e203e625b63d39ea25012b4997c39c0b0fd33c245b54a9b2a89dca1a1bdf323145bcf6ac1721685e16299f0d67311d2b76467e1d72a7a886bb031d7373ddd4f2646d5111897a0e8650d64faed37e7c431a90bcd2c6c0476903a40af04082546ef1c458039a7c501a46f0cece7c734b1e128825e984326d7ec427557610b8b412b33488df8eb90b5e64eafec3ddc488a1fc5e7696e23eae79
                        else
                          0xb3041eec873533b6a2e0030b5bb3e12eac6d6fbba948e1eb0148d6d40d640a6073020d8942adf642d3de52bf3a548cbce4490eda23d2a85b20a48b6abaa3f87f60662c05f3456b94ab0ed1be9da1094f0594621f56c20eb8225b5b570c29a853165494ab52f26d4d89bdb1ddb340cf0967b9ebb4198a3705450203ae50f58c6f166c4dccc539b61f18a2999b85af75ae817db062d3b20aacb7f187d8433aa3de41809a843394fd35a45884e57c42aa12db0ec1e4e9b7b7420e8a035ad303396a9eb534c0e5654df2f39d1a05bd355258c9913702f233c18e11b545c200ac1aac854cfb034635a4d53874bf4866b3ccafd12b6db99d9c05405c194adf6a98820460113d5e454c7af0ae9f354d4c5a14f162823222acc5b7006a1e14bb0a5a50a1c08c59e9ed3796da8316b57223019450b551def1fc04b8156e1d6a5a528aaae1347484e46fa
                else
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0xd618db446983c941eaa4874bf2be4816e88b86d0c2d8b8ce650497cd458c05ac7469d05cc7324050abcc6b89474856b95181a6e8152c853187ce60032e96b2a168c4ad5b4da5adc4cb3d62a34a42886b88003a9c99d6cfb70be76ca7ee2af9b53e594ad60be6e9120b49118397b0562386111aec002c8ec17b3ea1c24ce06f5c18e2b957e4895e02d2f151dd456c5e5f0d2d161d2265d9ad42985a27b6646600595484a3de21c10b8de0e66845d010c198270839c50989879261a92c07b8ee4925f823266c308631fa2714352e90ead268e99f5597c5db87be419d086c17f1fd77bfb9642dbedb697f1fcb77c9ccfca83a1e282794687d67b19ef9ed932be934b2467679d72803b34dde3ad20a55b2320c04b4b4091485930c92eea9cfa1a3aa591c1a0d7081194e6bd5044a79bac84a610221fe1b8cde7134ece27855214eda9703356d626
                      else
                        0xf2062286b3c19ea3d53c1dd849e6863e12b1205b016b85bbe8251c838cd2ee979a08ceece42857899509ccb5450b8c60d330b54683c8b3982c75f45c2fae31295e4a63cef2bbbc960f90536bccb71d65a5544074987e824746fa128e90771deb48491f9064989934c9d4718f5ce6f06524e438cbf3a797975033cf2394ee74a489458908c4cd664b2e55ba95ed1d3848a853f5375b9d372aec9ba945b1b311ec0841366dd0b1551d85a0112ce246d2143c29dbc19e305f707ab9f1a60ba85b365b462e66b7cde6413b20fc330e9bd8e481c51e503c9526d01f514e47411366adf815d43500ce8e02d60fc1fc955bb718db18120d68fcc077e03ed8635244cd2b68e32a6b116b61171df1e55385894c27b391942ccb1ac2f281ed4c6d64b9945b9e499c2c576f189c5007cc3b218f113279537bbc4a801f18ccadf989da119169c80a11280e9
                    else
                      if c < 3 then
                        0x99a910c46a2c61d41fa23b027dbcd2d21f2a45394281f358a6ad7c085745d9aa809036394315d751f9e4349590e1c6a8d96644df7e0cd77e1fcfccda15ac3c911b98cd97030ba08e64b6910e28833df3508da661a48454df9cf3ab3b60ef00f741fb8a92300650cd9ae15e374866e5b971924cc7d83657ac80f7b3b002a46876a52eb4bc88a3ac1e8b4865eec17b743ccaa0b099dbf421d2cec034947c90e4d55d1ee9d4f2a0ad4d339314bacd374fb7da7fad8b37010af2276a431a1168ce74c39a08c1d755be118f18f83bd286817aa5282e16282473372d1b2dddb807691c498b749b1505d3a72e6442ed0949eb11ae5acf360aa174d8d6da2e55d384408769d8bd6ec0a09ee173bab71186348550671d75af5790a2eb15812ac2736c0266e08cdfa95ad3611de962aa9362495d2f17de74e5b818804868bccf8199313c3398c80b0e167
                      else
                        0x8384cd161553258715735acd698b39f117bcea46d084276bed7d92cb22528f5dd4341ec7a90b4fa61d764839a5aabc736db020f3274ddf2d400142bab833df37930a0170ee6cfc16ac6ef40ca8ed9fade60b2807f212da6aca9e7e39e880dbc1ec36762a5a37ea97f530a75d001d9f3652423c3cae4eed2bbd6c28b995c92c538a69a7dae22be83f612c46644240c310dc02b8001e4f25abd63666e76451128e40fc3e67c5f37475e3ab6f811f38b6def4cbc03616eb0f1d41a32e2cddcc89f132e1a0a9fc38b59a51d553db3616c6e1445e4ead847fbc0276cb5929d925052eca744d4fb891ab40c641131244243370b5a3fc12c37b2a800eeb68264e7b38baa290e38dc26d5385d864d634630811f0c0854ba4c02536a6a79b558598157814db0e7193cddc113cc8a4da9b9620c0cd451624df190e186216333abb10a32f57d9c5d072ec5
                  else
                    if c < 6 then
                      if c < 5 then
                        0x71002e182fcd6d1148a3dc2c305faea99135cbbe73bcad4c64b8999f9ceda349a07900010c8b600c4cb1083a82655b891c57c92f79f3dda0d86b49b2c44d8e19618bea283781ba7512dfa11c484d7036c133aab9c6121379d300815e96257f3e108047ea88bd4feecd46662c6913a4df0cb8261a919d7c63340d5543bec1aaef81056a766ddd729d4805ae82305f9466a69bae40c4e4caf09a0a89989357a1aebaab3888aa4e8d734b0ed36b43256f007e40133147da0110ad771445f9e6200ebbac363956ba29ab832bf0747cc02caae2ccb70c53edc22cc4e5942b3db7926862092d498cbb72f95ecac38e285b7ea06fe9892615a8f13fca2b552d14e486b9d83f025756c5cf7ac702200d11d2e1924d5dd2958820a24d14c4b19a1887528beee16143cc868da883cf0263cbc77ee197099eb410b50a25b961d9772271873a97629dda10
                      else
                        0x22b1573c345b7e1b0ec5d7661c655b0e08c62afa318487e0a299679c3a5a1e09b5357bf82d09b9ab7b937a9a3509594e153491b429d5035ccc6a770d85167992ac07849cc515ae143183e6138a43cf668681648f877065abad952b7ce79b66749f0e9b90969cdad8c4707567dcf726a616c276a0ae54deba5077178a1095e0258c555b1e5d627c87ab573ac0248dc337b557b5c44419ca18054f5ce87627b7135438c696dd4c2a6234c3304350fc30172ccaa627c6223733308712c746bd42db764253ef900a759605919760496b9c072039e2565a7559735ae7c77a1cd0cb2643c8fddfd206948acba273629830e2a2e09ae4348805b630dc93a65466ac292556f6193591a231048b12f07506657ebb5c7d93cab1235cba1e288367cc8dbb6c6c8818b644390b96a99cd44728bb0d01e38e3ee3cb0b7e97bccea73fb8f76b12f686309b5ad
                    else
                      if c < 7 then
                        0x2f996cf1db7603ad499ed684baab196a4cabb54e36385b4dd9e44982eadd89b3ca06fadb090b1f0b699e340a927d3dd9de78b0e1db302412d723c8c5cc34f6b871d21f4270b839b0643068b23826c77f0a9675a410e348dd75e8937d6ff399200cb91a81f0dc2aea0f4cf19fee282f58b02619b40498d71793960d808d39b88bd079a15d1a8402878f1eadb1abe48d161b44b9db424553c9529e28c80e94e24a4f1fde8e867757df6a3015998672a1153a1980d5452d3ab3715aee3ddcafc6e66458e8b6f32fa296d93b52cb3381c08c167c29b91a6a25c7dd378b0945a311ce294884d6b067de1d04477f94ce246e787e3654b25c2ce726f4b318f68933ad5d42bb4ee7d4841bb789cd63f312fae50d99cf8d2d2a912abf06cc35243306a7f6ad8d70e7a8fbecdc13735b76c63a278c761c757c326330c66c0ea5dcc81bc5e681f3a42935a
                      else
                        0xf9e7bea981f6377467fca09bf11a63b6717ae1854a682d06d68f3046b442239b690073ca2a8caadb5cd704614bcca09ef820bd1ad3aa62d51951bb6746b386899c0ea1e71217d4c608242353ca54af2f3c971df0cce1f61d31a7ab31868b29621a3ee44a5832e61897d5d97848a1d7e1128934b6527ab8a18f449598daaad69bc6d8e761ec1977b7dce15c395f0d7e7b8deb992810759bf2a6bb6c027bc13d33d42debddd8495cadae09ed5ca8ef3a297dfa3ef7f5e544839351d6d2abf7c5ece32b5b80eecd488046b0be62b08b630fed4406b44d833b0d75c77db1281d373bcdf77275e5c0c308bb9a8a1cc9cc21b29c5967cf1b12b861871c129d361e2647da55462042adc98094249e04c5052491704c9725d4208d9dd64b600b73c01afb11ba5ad17179b05606e4ee233b2df6356daec7c4c315c951842b203bc7088ad20b84cba80a
          else
            if b < 9 then
              if b < 7 then
                if c < 3 then
                  if c < 1 then
                    0xcdaaf69dd048d61b650739e3d1095bb33a97dcb6e18ce1c1b313b26ce1351cb6fa373e8e9b654e6151323653ec9138c80077905e67f5090761bc411ccafe184a13665280f9bd32fb02d66674c8d898bc8f7458c5591844f0560a0c8588dd6d7baf599b3a7df4245ad8611593d8a3ed963c1215c69ca52dcb84885a15e3c7d5f7a7299220538427bd4132087f21a0fd1dd5898d897aee559840ae89bc9359c96a835903cb8fa543db9e96dc19713c8986152912d4d8964dea4370b760281098a1e2e3c432492de6a11edb1cd18c2d066851324e70f9333f2891444d86b28ca85d2acd62a62b47121c8af5bb0581d1c9e23d9d3242e9b125b6807d6eee199a3ab9a131796179144a3cce27b5393456b26ded197918491671bdf21b20e98675e3cd874b79077512396d5b980db05d3c7a3128b1402c39a64be3bf70079da7c5e1b8d48d4206aa9
                  else
                    if c < 2 then
                      0xf2c2cbb6a44b155f2fba34e72351cf5855b63cb576c694e21a40f32d3aa94d84177135626790cde70cc458b4fc1f06d295545f1b2e60a6f1c02a346d51d58297170e6a601eed5ee35ee98db409844e5a2672f6c2b9287cb63976a8846c12cef23ef554ca92325264435b8ae4cacf251d521e297bf10282c991092f8e0cd01a1e2b48e3aae2c8a591e4c1042d74bf1d753cb5800f091a6228f0dba879ec07fa5dad64db474b7b3272a606875cd761b91df9e7a714097bed90c632c6d38531600ebd078f2758a2b0a07463824b75fa740027a275760ff33af0adc6269232b3c691a6dc0358f0829c661893e3359e84f0d2805e181df96f90c7097008192c2aaeac099b327363a3cd31d7bbde4169db8ee028565590edd8ec2ec8709219d3ad3271aaa13c5f555d208c8f3976124da8f67c6c1fa92499009237b7add37476277c3ce9348c068ee
                    else
                      0xa47d5535c7835d60c96edaf6eb7a0778d582a10aa5d83e7407266bc55393afb3a6bacdab797a48b006a4c99cd414e14f6a518c067340bd3aaea358a7d769138e7b5a168bc650ed023b366270cc2162d60252e3030575c055f73c69fd449a725f410f39eecf10d4444cbb56e5716467ccea330c9b6c2ec8040c81a2ee6ca6003a738c5d718e773566f49aa4eeeacf1cb6ac7a32eab287a1d3f9ee4d73a9fb3b61be18e32408054612c13436e17dc490231f61b48b763e085ec3335b7c7915f8744ba89c82154c71894cd93c18c1a53b71a39b14fc4c7e9571330ecb68361a8a82dab01898b2591672c2c7c6994bcfad4179071f68dbcf1e4bdcdce80e69f54d5c53d7b116ce66374ad1c364b8091a7133678653455adda60fb15da08dab91d0426e4808df9577e46ead5967edc637053dbc046c282817baf4be27fb6f8a81cc8af47a0052696
                else
                  if c < 5 then
                    if c < 4 then
                      0x49706f80971055d4e90e6238745922b258874ec939c9ed2b312984a99efb950a8fc70250eb59ba8f5663ef494ff39915952c07ec520df13698204d715002261643ccc38dd862bc5720164b35ddcda23aa85f1297071b9938b31b9d7e319798925ce9d636d6769de58da4fc075cbcf50e13e3f074c48b999731251057a25497bf33457a946a05b3264e0a46e15f2f07a8c86d22329d4fa91d52d09d92dd13e7d49b973c89195fa6527391520172a9667bdd97396d6adb9f5cae9f0deef7d0dbce61470705b3942394a99a99f49829461f316026764d56484e5e775d3ab0797067552cfe346b7a19b6d9c9c42048f330c8452d20c44268d8cd5200dda9581768e369455fb1f71b6820dcc973f105c86d48640066cbc6abab2de983bf26944b268336f142de8b2e2fbd075b696e9d93f2551716d1d2b57a04a528380a63708415380f786c4fc86
                    else
                      0xa2b544c47d35766e121f011fa0e768f0a74a18de314c839cb0a1ccf307459acf0138439aa796d633aaa752ba52cefdf975d8e3d6e71d3376f764492747671b6e498f5cf2e79a101f008b24de646f55b437daee56b04b80841662005a13a9ccf207bb1809a46a716d67f2a6e4df9580163d1e3cb5b0a1eae60671e3eb00aabbccd011f94473a2485bb6f78f56b845ca95d90ab038ad8710c7310494046f9d57bc1243163bde530c1684c91667434957745344503b0176ec7fa2d041195fe4789d75b553411979a6507bcca62606ec252ba6789ab8413f82e6272ccabf582f2f131c49378b7f3acaec7b88d12d811d3b467ad269877c80da5a4f41f741d16f1f3e1495d06b4c4d63a30b0b9788dc5ad31860b0181d6fcac97567ec0fc9548d2bb07ede278c5c4bdaad21cb48db02468576b9ae190b23b944ee734dc0865730230d1aa5a9dc04a
                  else
                    if c < 6 then
                      0xccd39aca9be7dc0da7979ee52876b0d7b28993687348a962ca43cb353ee5c846a4e1e8bc9dfacc40b3c824d9bc1b47ddb497ea415bf9a20471d689780e23907fce575a435db96a10e60c0e088befa20c266da9fbea92d153ce12652ec5b9c32fd4d56485cf0f37a22d8bbc6ea900511edd529dd9e4d4d977aa0a0dbaf978af97677df903d8c405436467d6ebb4d1fdf5cfac5ad08cc97e1a4487486a1f9a2dda648c6fa5dc0e32712522077c70d451b254a30d5adeb63a4851d350e7b6a3c667c6a88b1e8b633da5b41dc5552dfde72b0cd55546a47c1a244032c70aef1b9c0ee65bbb63b446f8840b341b31cd0693a0e86641803dc5ea54276ae546313ca7a5f8197b3d36c55d664acab7b1605ef059c2c3253b8cf35cbc93ca3da45f2f73f126fe414c77c495304eeb28fc159cc8f0d723ade2245082c5487c1d70c2c9a325ef48e5928b8
                    else
                      0x850dd61065b99e803724adc0b688f45f26f60c67f9d1682ba4a22d09c8b83c6855cf0bdb08dbe81d1738a0fb74ec92729d0917305147b21474adab53a62bafea9ad54221d186611881a70c4e3b5e1a7e4ed943880cb6744a6a4c7e6811395b30c878b08a7867dbc0c3303ba09b2c8457948e6ce02401d72aa17cc1157c2f0d6d8ecbc3f9b54e11ad6b512e03702d68e89f251664b0399509579de548592da7e5d7d60e0e9405caba5102cd1d901a46ddaa90f5b3e9ed539f85a29f90d31d2e36815a31b4ab709fa31a12140ae9d18276ed7c2675385473dfa63cef7415d0c36de3d1d1ead518e5e719d904a708f0960d0981d0282bad33250fa1e261e8fe016f14dfa2bc4fa59eae5d526acfae2b942971a158ed8efc85b51ab57c278ddae46c822b4e85ba574927abe437ec53cace3a3352dc80d902f82652a2c8cc7912b843066c68b3a13
              else
                if b < 8 then
                  if c < 3 then
                    if c < 1 then
                      0x4f50a6b7686d846c559717e5ac46597f892a5d1632e028b87dd6af4dd3ce265cb2599076bd361978fccc7fb2856074212e70990e510beeb8fc14284229ad20437e92d9ac06837e574cfe8e4cb0aec61ad8120099eae30e188bc348a568659c0db5a62e601446a04a13282f3b4cb2617ceb1f873923bb1c0d298a6259c997afb2f53ef87b847bb34f5d87b9c7ec1bcb61df89f470aa49488320b76b15af36299a88db3fb95387505ee1a5182c55a65e77eee28aed2a8cafc539b2b0c35e13cba9ecf58c4189d6ed53e3b75a27669d478649584d387be87ec5ccc1355e0b923a54c1a7a31659be30cb4685e2f2f866d88089aed55c33589c62912348b2dee9f48d9bea6141174dfa1c7c5a498b7ecd84bb760b0c51934e3cb589dab1338d2ad21c49e619dbb643c2b2ec43b56f26e3dea135871c9d8daf2b81d59a729248f786baa78cdeebc95
                    else
                      if c < 2 then
                        0x24fa9998a7d426f18c94f0b964ce6f45abdb502ebcbce1e481f3858db5ca9548344688f72a9386201d39781da810f2e8558aa860cb0e279df20ba03a6d0cab367063a6b71aa85ce22d94021f4153b0954accdd6a968236d3af141b59e970b5d71b6584dd04a9e34897690025977e8436d84714718be0d7d54fbe818776442d9701466a390a4a2e3c1a6f8ba9d3e476c85b7241092d856391ef4b45649e9a50a4b1ed358452195ac89798c1a674b74c55b8993d214f0b26ee91da2f011ba49e4a3f62d3e8065462f12c26c09c1ad6834f6712037d4a714c9439e38b08a1b06a96568df28fe4295529c22049033b4de9e78059449eae33d6ddaacd6721d484c03ceb9da030d3bb5c9934cec4ecde75e4d53698d594ca91a7a9fc2d3a72a4030a17d27c14e03de45b434683b5b8b6b46435e994207bb3cc0d8658c2061d04eea5569d746b86a91
                      else
                        0x11c4e9712b2674f6bb2f2018cad086d0831fd21551c1c8c3ecdc9d58ccd3a6fbf4bf91b11395501ae3c965da585d2335bdfd5347b4fb0160cb5d169640998fb6c119cc6b5ea34bd4c88ba160a086e2404e7ee0f11013ccd87d04a73cb9d8b7f0e02b1eaadc2a3c5db9a841722bc761e2d835ec1320008570d8b15f594de4e5d99e6abdde1fb536b4aeb627a68bc0b5b614f0697ba74ce72cdd9fbc62b29850c2e1daefac7b46c5ee20fec44eea3ac3a815ccbc9a8a8cacf06475920971978828bf259c3c1b39c0f25d6ddbac877a17f1dd18b01a18ad8dea0a33199b36679dda6acc527959704a9b83e5d748c38f584f6cc9d17f868d44724f48a81ae8c2c86fa06618944f65fba34e22e1c151ebe5cca7c820910fb6de0e00ee3404abb15d4b351bc4993405605b1dac4f0db934c61f4784d35082defc410e5de224333a3b51f772eea67eb
                  else
                    if c < 4 then
                      0x45e0b88a0580946c5324a291ce08865a088eb6381a674704cebd20869ce0c9fe41a0d01e401672dacc43e824b214b520aa03b498adc26d2f3ca7899d825c6b825e32bf5a4c6ebdab2785f6285a4b4954e798cd758458a4cb931eb28a31cf20a84452d47ad4890a0d36472df12c931d789de1ddacd5da486ac9e22e96d2232c635a41fb79d693d76d420ec70b7ae80970e2b3d5a0a98b8382aa0aab15834a2b6cc5e29507ee02d50cc948a33ee41fed94c29aa21f4da47c628c204cd9b292f950ae7a7b861986b89e24ded238062496261e93bed8f8ade8eac85b6b412ad38ab708cc0a46df7935bb3cd336641812a58d628733bae4fc8db333c732672f3a1c00523c3d3969f1b5e028f9ad375ddb86ce4e27a0896401d5e45286be04daaeb91fd2956692fb65bd85500c8d15272309ca50b11a4593dc4d9eccfb9f71bee13b0074a6d4070c7
                    else
                      if c < 5 then
                        0x405c0a67807112205fb4f1fb218570bb086449d00804c3570442ec15e1b06c7d78a9ab1bb7114ed7084e20e5257553db3aed1366e5e11b08014eb08060931842c45cb8485e63b8fcdd89cf520bb9d6c9c93ddc46112a4fc84eaa62f32d16f339ee18a335a097f1c916cda111170a100ea22bc62a1e9e410223c4e52da3f53d5c39cc1854da6c388b8de63b30c4a6719a721d47d466bc0104b806a6fcc3a039aaac4fceaa4ac2c0887b21865b9780cd53e61b4c24d920f032a654b6672fb90ecd9aba690658eec4076793058bdc21a3e1dd83c0a01faf0658754f12ab1a1439c8e21748cac517cd81a875ae790b630702c64583b606f5aab373812b8cb92d8bb92531093bed1e988d2c461858c836c976e1a262f8c167d871d6cf28fd751ec8637580e7051afcb54e053e972e2c25db22caad40cc2a9b18d41f34f9bfa175d21c681c5c89500
                      else
                        0x1abae5e617add13eb4f0f1ba9054937fb5386c5449a85b21de32bce75bd09bb1128838e890949bd78ba98922966ca4c81ac87a13b17501ba445f0c16459c990793c0a338f35bc3386a1391717dc6dc8f10e6902d422e0f62f26c75245cd2b2cda0545fe66d715d2096ab43a02bcf0460f98d7532d72c91d510f02fadd9614971086cf228a83bd21147c7c6b4ddd28b17760281be0b23d6e5b008b9a2da63c95f8c47c63f0b7cfab20c789780adf8ae77dc568111befe73c1238fb4fa2046ebc7e84be31d1972c34c2b2cb810c2800601c5b4c0aad8546e96521c0f59ded8d043dfcb1dac1b508954d39354f172d0c10ad4dc4391eace6010991c7e5ab335472712e32ece80c42e053eae0f689207c291d6f360a2d81e9a7b12d51897998587227960e628f7ece783ba1988ec338ba65739814ef704ef4be745f2cc08db3a3cb020a0a1ce709
                else
                  if c < 2 then
                    if c < 1 then
                      0xb60b412da36c0c62a5b0dd86f348a17fb6e26e5290070037cdd26ddd655565f317a3667b1d685b3eed63925ad4b366f77452303ed8055ac80395fb91cbc8f1c17be7ebc743538d9ef1f494c8795a81f46b1ac7cd3f3f25ce4313bf840a78676ad0e87ace5f0f848d58eaeb0d2545c8bfa275bb3d1839cbb45e41caaf605c456be009a49652d0f52700b8962bdc79fbf6c396c7914645454985d4ea10df15a00e12824d382e7e39331611b7ca90bc75c9b28256f0de6a13b21eb5f0e7e858a6319b59f8294b89f33827707ecfa1bb3261a855b7cb2f8b7a85e1fc8b154cb03011eff3056c1623536927ba248f29829439a4952675f9166f7cd851bf0e3cc48dddcd574bb06568c26872d5621953a95ee1c5286b39c78e3adc536fb861d296524ea16123d12db328248ded9d40b378d86ebc18e4a8382dbb84f26875baea50b14e37d2058d3f8
                    else
                      0x171c697a9c8cce9671168c1419ad28cbaf2c791557af28196f3df5d43b430b5c0ac2a42c1c5644ddeb115f91b14ca8a5432b145ab56a4a5d25cf52d08e27138d39f9292aa4e88c083d3d5c1dec0c9a66603d92453efd2caac8ba8af3ec283d153b53a421995b3291c82863f95d524bdb7e70a86d870243388b89914c410f4915e0b3a076f28f1a839728c14aa6dc7209a349b59c830772396e6834168f88f4c3b728b0f58c71b8c79e0eee1b3e280e782aa082170e98f79f167b0a58989e32128643b6b5537459699a2931c77738a96416e90f500e157760c334410d7e98726bdc474133393bf8423b8b31a48f268751d9edd022d11141673379709924ca3bb59a392db1581940baed6a38456d4ea9781dee66930e6548350db10665840db970817cca653078907d10e5bcd3258d445abd21323a593c120721275201a2843dbda87911fac5d
                  else
                    if c < 3 then
                      0xabc91c526297a5a657c7d5b02f95a565b009d790f2dd4035db2b272d47335b3631449459d9353301b0036351061db662054e91039cbbb50e4d92ccb7267cc446058ea23d040a57b235ed60e8e357aed76492509a75315e18a58d372af5df78513264711864735e9de695449cfcac223b5bca10c3542125432b528846ba337b27c74e69d093b669e06da46258ab9f4f9873a96ef6836563c4b2687cd48497c35ada90ad982deaa03092de4cb5babd4997acd5a47340b52829312136650a232c7ccc258c7384af3add05bbf09131ba68e377a6bb487bcdd7855bd7261a1025df8027f8aa9aa4ae4c944955aedfa4489ae970e6bc26f03d5ea96f341b04a3b8ee3920511b09a68c7d8517018927e78218b4e5156904dc6848f32bb9ea62dd54d0636f3e27566998da569937a8788a3b92db3dda5e552cebbc52c29eb29c0085eb5232a7248e2c
                    else
                      if c < 4 then
                        0x60bc51570cefdb4bb76c43da406a8b9142025c214d6950ab96c5117d1072c613fa336b376b32e3e26e33424e15a7a7facdb3b80a0b479071f374950616ed742db4baddfaa67a5629229e922e181e57388d947e25677f34805a172268cae6c7f14b4033e7ad12d552310a62e294d6643e1144c5ce0f2f133b45c1ece40d3800ab2c9374ab275cb0525c75dc11458244b0405f2405c248d77d0705770d6234492f84183fa00bd90b9be0ea37258e80a459a54e9548ae22330cacdf9e2e746ad7f8ee5e1b1d885f543ab9e81a581639a1908a47c48696cca41b518793a143db855bba188c81f1ace26b43f6d9579ca248141d9532006cb4aaf691dcec2bd47cf3dfc13a491a7535d0c3b5960ec0331be9c359c4708b1ee48bb1131458b9b803a6b83ea5561db746534e4a8a16162c83a2762b3ca0fa390b6096af119b96070bf22d2c8c6a71c09
                      else
                        0x40e682b0eeed60067cc0115db136ed6386dbd8d70a2bc8f8e32073b4c3a59a5032415c5f78856a98a39df1310b2d68b6dd235b7f236c0ac2eaeab571590376ecbf1210215b91e48c11d3e3c3279280d3d9998272cdfb298595959cabfb609cc3c8a0c9ca4ce9ddf646b2488a345851272a8c2997139c023b0f2a5a03588d4876e9784acb75a4ebd1a05838cddea4102360629480dd297ed157d0f9a35881d158749e0c9e861d06920f76520d67977418ca54dc4c6c1d82a37af24acee71576d12f77b5a185d42bc29f5cd72de0233295b6e7d59cc201e94e623d42ce958e8b24408c0b111f39186776f780aec75c734f4c94b8f01952451e5c4a7a10ba748d96c7b8ba1899183454a9c444cae904d0ed299b09d7e786585f8d0d91dd9a097840719c18ed80d79587094128a57539b583bedebd49b4df9d2ae2343b415def999d48427651536
            else
              if b < 11 then
                if b < 10 then
                  if c < 2 then
                    if c < 1 then
                      0xc375685f76c18f50d90780f5880d51a74755f2fac7f0ce5446a917bddd2b40b418e5cdc08500dd65edf52c0d6886aac0c0298846db05e1190c0aa48dc05a9d0f3c125a59ebaa4b0b9f6bdda138dee0660f13009ec9457ce62002d0ae68d6ab61d23b89341927010d7850ed2ec422b18b31aaa098338f3f235a94dd2cabeb58a0608d5a1f061f36b5b82109eeba2cb3952ec9d90a215a543e46898e8c220ae07c949c661ef07ca15cd1716c1fab3be1cb602659eab62c6ab65077965b8732260b7b475d31b78ce077f0d032514d20f062b6977f55295a79d7b38455ae5a20a110cca261330825dbe386d1da0e698d0661a5242ad3be2fe306efd530f59a825e6cb7f32b30f0ceba385a2a292dd005949c73a065d0d3989bcf60cb90fd392104504699c3bce1a161b1a2791b5a9da44f82d3227b3d602c4e99228ef6b70c6b4646524eb231373
                    else
                      0xc5190824c271e974171081b888dd5868ce20280e9a127aa2bdc2903dd1e67f09057378111a685621ed5842cdb72cb0d7ed089816cb4168ea1a226a5318f5808a2ab22f5616a8eed9bdb1dc1e66296b77dd880c778845a8227c016033de514d82e70a3652d8a4ddcefa3ac9c90d38a27522ec61b99feb832eecd4613fa5bae8b1f2b079748c6318cc88b292d91daed872e02874e3cd8b311c2c533d8b7079ad14920cf2d67697014f2c33e1269f15460f2484dc2740246d24da9420c0c648a1ed62562a388d3b19866bb32d66a0dcf2a9c1421ce9619f32dea275e6995609967bdfa5b79a5a2b0c6a8321e1b261acd56412ec7b5d7b49aaf188b9a6a7017966c545c60756580a2b2f1e97410c7986385246e1478eb09be67c73baa24bef75d2af47cc8e3782d6e15c817482eed725f316e2af713014143772dabb50d4d48a89fcdb9422f2cb7
                  else
                    if c < 3 then
                      0xba7d218010e1c4c9b81f7f2dce0c05c15eb6ccc4b67e11a5f174f33866ca9bc6050ce1b5513130dbb3f8b547dc552e72be93ebb996284708801207b6e6719536c48285061060545618e590c73385e722956ddacb81855a395d734aa063be26e98e417b0c2e746ac86f61dec006421f0190d93f6164f321509d2a9b72fdcf1df306ee9c5860c334ba870f992c6a07b28a55034db79ea8a280ba9dc4579ac01f516ca8cce520881316816d4d2194e73886b29285d91c4e938a965238e2b3d081a6b282a9a5f452681aea3c01da742cc160ccd83ad2ef748a3bab9ca3f3cba44737e07a23a8150db679c1d964ddd77f34e92218a1d18f30185e5cd1e1321714aa8e0d20575b3a79f830120760db10900337f9878934495db4f0d7c352c35a2ee430c53159a5ac5e7ad1006b6cebd70bc3a61131968a411df8fac22a1528b7ac5641e04e577a0e0
                    else
                      0x58ee53733d7bca0d96dc27e5e4c8f2e5bc3475f7b754be3a9c14c901363bd74437b8936df31ab62aede1c1d848256ca669c6d66457af20b7e2d44e6410b5e136b7dfb89e5e78ec273339753cac73ee4267b5746acc280a9338c889e26b8d43a944108089f53cc83a3387080e755452db7d345592a85d296d10caa2c7048a204886e7a711a694efa1a8f15de74b70c828757df016c320e17302be994aed9b877861f25a560d3a64cf33b4370c94b6c517c4f1cab082827ab0a6b79ad41db200953ca044beb465dc60a670bb4d2b36b8b55598793d14e9a2ba5d0ee51276cbc297b02fad232cf58e8f4245a177ed869111eea2a29a0bca666eddcc1ef29e53e7d80ef41dc62d96dda2182c135533f50f33d7868e999f426dca43c2ed57cae6f87b11d8397e44155a7e232d4a46983b09c27b2a0ac88df1280d02c6ea76bd253d95aaa381b60ab
                else
                  if c < 1 then
                    0x212cfb1edb4e019cca9e429b6fbe61d952486107dadce2a12965c1c12ed820b02f0c4bc1e40be3cfb9a876db512795e88070dd66a251b8c46ec44d34b02d845cc3716f405f6e124e7890f4adbbd7e2f95f646b6fa3b29bb58bbb6f70ba08bdbc644870d4b9ea8e55db8c85797091de5e9ce3d5395abdf0425ab97375b27334832f4f3b1d100068c0a46f64a739d1285b78173c70b9e2b6c2d622ff27528187f0247227120fcb63d0a8feb6c7038bac314ce66cd3c9d0d80c949dd7cc363249fb65e0880e91bcb9d61cc9fd4ba7a747d6e54c6e34109c02e1a1fa2f76fd66227d3103aee0c8f145879add7e7d3c799799f323ae5d93a6a313d054060800a27c4015d0c5278108f0a8b5193b14f64da115a2a848d1e766e7a5e9b7b7a5cdce3cf7d2b250d6e5b144554747b89527766378a2eb0b2b239a59647a945bd42aba509516dc35aea6b
                  else
                    if c < 2 then
                      0xd9be4e28c3a9d2061b6123f661ee59e4c6a6489d9b9db97893bde538dd2d46e07b2f2c2db8916a45f61ea9a611c5a10971638db2a268b0314543a77bc9004f170ad9328361ccb1b7efbedac4285f97057b14461b7644973a6426df3ad342b614d1e74e20ced7f0a462c69b990623ce6534c9b9a03244d3a0104bcb9937c1ab779774898374b351c33ac60cd8b2ee998e08ab43140bb83e50044cac7c2cb22b1d455e8c2a59cf1c6bee81e339c938d4b8931e46ac9fc772bc2c2c80065a3f3cc16b84bb9f139a4895e89bbf366b1c01c731114e42f46dfab1b15785dda04278ccaa235f283c84a49cd72f4c7bdc001ce8ab846c0acd7898ea29080ac1cabc04c35d37b1a92b12718c04a06df0e71070f6eabf99783615946c56d4e1a8abb49bab432676710877e6c1f968be753650e02c7552c0167816b884120a99ccc127123608c248046d8
                    else
                      0xd20808d04b9371cd58cf79e99e735480ac09dea8274da05ceca06ccac5e56046ceb68e625bc4cbb46dc9370c821429288c17d43a09654444cb8c9d7297b130ab4b75208cea53b687b757ede74409bc1367dc4c78bd01d663b87ab73b5f9b335554088c88b2db04c9854d742bb7278a9b225fe1da076cf77631f38262b00cb55e444cdf02e1329fc178b26c24f6b4f443dcd824a69ecb2872c87efd3016ce9e51e540051276d1db3964cb5220b8049306413c42c29790fc32b5ed7444344b55e8a9a64cdfc661e7ba6d3b8848bcba36a327f4ca2d1f1a656fc157900751a371f5c7ecbdda69428490256c5ba208d2bab4403a0097c52705433a4606ef7e02b565b6dd341b07b626d27a4689542917321e48e689ce8129239f3ed90ebb4989141c74ee842cb0b6e7996e95c5d2d2c0f536662f7a0d31986b5aca9313d297913ce00b45a6bab92
              else
                if b < 12 then
                  if c < 1 then
                    0x3656ce9e38d41e61685f25e2c171439c14eea8c6eb6d0e2d4265d2dde7ac773370ef340441be33c9ed6aa1b4302427a8e0aecbdef415e08460c736d7e444f9b4c8e2763a6d48c0cb7ac6258f56f3c53dc78c6889367a164afd966580a05535ec6b79ab71f4e7179241a680e7b89177d8dbdf996e72c543b1910086f3348fde0e7adb78d849a20c17782f0ebefb19558681435a4019e83404c96a7018b5bd25ab75969ea873d39a37820d65311e96302cb4199e76b3082dbf652d586e9232a68c8316a53dacd8b8d5f69fb0cecaa20a807e94ed57010a1cefe8d0d48304185c60929ee8570184adcd9148bad33137c205edf2dbbe0a886077b46ded117e3516860c8d4c882c95cc445443cf4711573db4978513c0a95f174cda10b75695ec0ad4b093248caab7d11c91a15cce07061b89c3c5340c24f10c4fe63cadc21dbbd122c94cf6a7a06
                  else
                    0xe55122c9442b9b1c553508dfa04e133c4afa0d286e40a76332e3a402a2da0a47f9452d457e502a8985e1e27839289acb923376420c05193d01bc51072b9d1f27ad148ccb37d0f96f85e046c7a86146d7241937ad229837bea4a0c854baaf723911b86d98708c6abf123972dab7c42fbf884aadfc1bc4704b073eb241d1fc89ba59577839b4c18285cdb83f1b6a3a557ccdd158113115115ec117582615aad690e25436192da8a980e402f31c84b13e81f67f4e10ca08970de9bc086db2497711bd5d2ca6073058f34eea9f2d83bc58dc95d23e37b9a77ee28e6bec8006a6ed9dc59310f833a997558cb18595337a5d9e397ad19176f35a857258201e43c5397007778e2c6c300b2698ade656c3399a79d2a0142ec100cca21e5b3cdf2c8197f50392968267e70bae45c336dfb977dfe4c2b9d30ee62617c9a5d4b91ee186b43a34cce2926d6
                else
                  0x915aad9b8a0527d8c195429e0f54331ce85f357ad9ab5e1ab9832459994efb74854de82af0b85d0454ca5b3cfc067b404618a574b24cadd421a2c56c28cdf00c2b958b68274b91455ea141ac4444dce7289cd08493ed112be89e1da962533a5d50b1832c7e2b1628f0cb846b51ef87cc475f15644e8675fd57b1603872dd8f9bb75de2c16b485f0a6cfbab8689e9c1284cdb6e1f368a90e263fb4df6c1450747e4b9ac97890c923c873170ae80fc429c113a39ecb045617772320ecc6d737d6b3a4851dee15dc9b383d5c90b2becc1abcdcb38e20d9f7e0617abc465ce9334279049db750c2ded9eef6a815c09544a5c23a53398f344351241daf2aba23ef5d792785940e196c4af2839d60589fd73bfc26269ca6b1753faa9ad8112d7d0e85010846a2dd91c8b0629bc33ba1621a269c55f379d2afb66b50421ba06a56207cc6c99299c8c
        else
          if b < 6 then
            if b < 3 then
              if b < 1 then
                if c < 6 then
                  if c < 3 then
                    if c < 1 then
                      0x8db5c59fc59d45c5c845d7d170855b51543c5757c761096f31f3285eee4d0718a49994eac1ae3179d842eecda486987305003a9da2c72cf378ce6acb5df9f1164379899ed53d65bacf94273bc44869d409b322b169a17baa4076b6a2e0758adb1468bade5076e0de240df95ba345f452a65a6c16955b2adb7324f7131edb031b2054bcc0288682ba2074a300f5578f30122562391f1ee630c2ed6eb09cfd68f054e6c7a06305701e11b755d5ca53a9048de50af96ec3ac4d204cae5d31184b55ca2bf2403a73c1ad46ce0373e56480bfc2fc2d71eb131742a0842cb9d902c847b7bc634a8eb5db6d77ecb4b28da2226dca628fdcfea77f3249aecc4fa1dbcff22b8ebb1be13c7843cab346deb475be50930eacb11c5991245e5b509a0e19cf0e3b8d73485237e548165507b66f010c31336b3f8d2ca2b9c27b920cbbc7835bbc8d1e9633218
                    else
                      if c < 2 then
                        0x74f30a985431b483e55b939e0353c4a4a7ec91c8134eed8a1e87c914d05c04cd66778ddf594975b2c2c057c07148205a6983cd7f25f917571d5a84632f4a13b8db4520395e3b52fbd371e5da58c63d78db97071a19e7520d5c9279df00b146f07d02da1255690206355b9500c009803e47161387f08c9e4255bd11ab0695ad5f2445f1fb3814bcdc258671ea14de9ee165a7d69b0464756b9d1dcaef0db03c0da53a19e21e186484a0dc993593759987d21e204fce128fd8fb8434fc4359d1a93edd0be83c245e2cd23439f01c0b817081dd6d030bb1b0a6c56ef0f2b8865d09d9ab18f2836a1baacd730ec60c6179b6dae0f59166ba2625cfc3bb09cdb6314c59821908d23f234ed6869ee2ac217970c69afd86a45569d2e858a45e027e45eaec942caafaa99334cd16a9290da498826ee49b048038aa1f8efa2331dcb13c0a89756c0da94
                      else
                        0xa1672a55d681f060efe1d81e54d72d704ce108aa6f78f0f9e82b8d717e0f659c64151a10808d87b4e75312863166229fe078c246623aba48a4a1f52cc5280b4569aed530ed713bc9cdd52c66130d0185db1acc151084014d9a4c8174005aaee5b47408e1294f0bbbf7966aea49157006a8cebed9906df794eb2d8c492d3a04336eeb05d90847950b1370ec0847cd1cb72b39d2e5eb19e2ee30941255bb79bcc7506d22abe917943beae25fdbb695ccb58a6de93c1b502c389ef3d8d8f00fb85addfeb6c89b9ba2c32f0d20c5d6f29eed5d97021b9bc8cde9d1d27c5ccda9b50b6b243c0c2b329f7d2ddc530ae8379f3996cbc979ce5cdf24b5b4e84b19160bddc6cbe912e8772392230260de79811acdf1a71a2a4531a3eb37090184315b772da996080c760e8726d8a9c5dcb12009536e99b57436eccc5387a0a9033d6ad812e2d921e7dd1
                  else
                    if c < 4 then
                      0x123801e1ff16b83f015b5cfb8535da4d18b970aa07a28d86225794eb3370b49b90d236d2a089c7dc42c2e986220641d7bb6634e098b843660664c370253a2149a3d581dc8ba1617768eb9a71eb698e0942dd5bd7aaa64bd0dc91b5a183b2d742529875be7baa42a6eb06c8058ca0f68a02027244f8605569172bcb8add5e2f3c994f5e909e80a1bb340ea003f0625b5b158346a03a13b27b492b04ceca648ba7604e4a8101511b1887259cabb2e6a439ea8cb82b91ba646baa8b57cad83b5352d92e773cfee3e653d77566a2e0a24e0c511f4723297abb47832720240119e98602ef101fd29072b77cf1ceeaa7d76daed1a7823ad1a52851db367bb1bccc804fb84cdabe55d17c4909096f8f2c8ee718cce5f64a8d254ced6144819b5207022395c04a42b249b114228c7aebad36d033656b8c1d4c58ee9a3548f523719573a519123169e61
                    else
                      if c < 5 then
                        0xc37e53166d6a290caf7b5481ca0aece9227ae2a3884a96b68c27935de071d771eca154cd1b2d7939c85c4dc04aa3ab32f10dbc38e29c90d08f509d79b058fa328c2639c4b16e7cdd5182ed4145b6d2c50e29a99e95f3e595bb902a536def07e66b97b8be03adae3e84e4191a43013781486b2801f584333446e0674c3bb64f4b711d369525c54171b832dce2dcbef6cc8095db798528a4ebfc2ca71c641eace889fbbe17fb46480dade1496caf0adc481d03527a0889fa72babc2c88553ec073d619757051dbe0570d872a041546093429cec265b34623e831781ac1f669764aeb107e56b1f2db6711840498456cd0a7016a730aa41dcb0390b8b6cae4fe747d6c98a7adb86d4e2cbf9e00ce3e1f55125ba6d81569c8ec6f5a5f5c7913ed039d7d589fa5bd2a1c46348b5d2605b4fb577cc6dd58e9b0dd3a3e358673887956b7ce7ba3955bc
                      else
                        0xced8586f0c781624b3d1d58a85964389b8dc7d0c17ec80a6cdcce0a1fb6d88342083363a75e0d7c6507109a0c0dd8cae2a9ae285b8f2949bf33178cc28516dad6e2364e3c9bce01ad2dd14913c8ee89a96dd3109e40ea6e76c79219491b936847e856a32bd907f66263dbb18e303638059b7657f2c0ebd05a7b95850e082622be17779121662106815992b30d2739e2ec427ed01b173ef82bbdb0e1ad27c142f1b8de0c5e1e66ca8d322b0d4ca57d1c54e649a4199e510be7e62cf511c1fa3dd2330b7e2fa239e7d60aabec00282b315216555fb1085a7ecafbcaa2c32b0e195570b31e937894e81d3436956e90c7937f3442d85f21a62ba2292a9a1b690e84c9dec1883a545845ee32913750c36db151e75d90f4d6d9de1760db27265cfbb76a1ec9b1b3a7581d69319a319aee4b1d2b8eae78729296d97eabf358c9403edb0f6b9bd2a710
                else
                  if c < 9 then
                    if c < 7 then
                      0xe92b5b1b9024465d583736f921b1e8638393d19a746010ee439f353455830ba8390697f13f116705998ca4d342235dfb9d94c02f933746f40ae02492a8f49eb779963ae56be2303c3ab90b2981ab0d962ee6bb41b2634fbbb2980f15b87f435400ca6ff2c18ae5a7e264b7746cb4a384d3b95c753c948a7397948e82e76a13ad29d37ef56e259bc34d494e5826235b7aecbb763f2bc1311a6ed95a5d8d4daf6bcf204910b4d451c306bdc8c8a3a1b056e3acdd4e30251b31ff0dd13b35b21ec20de40ccea18d4415645ac108390d3295644c573d9a5a73724788718c9708030f19c1ba4755e712ceff25dae6b1408c646fa9625208c786c760385e0e2d8714c9a207b3a19378822e64985e8c761d4e6bde58722b8b5ecd017df045280f14f60b93aa772181c76a48f15d6a8be50d44b511ece718927c41a6f3c2db9f23407285b8ad9b498ab
                    else
                      if c < 8 then
                        0x99345291c976d2b78cca9f21d7c166041c77ea0182c79b18232618024412c325dec4d8986a29e8cf718f2bce7b65fae66ab5dc2d5e2227bf17136d76cd369149c0a476445ad7521e0897783e9348730a2b661544cf3510142c4132154e4b1e5a5dc7b4325c137d453cbf443393c6f9f111d5b99819b1471da1349e683eb186a33a7736031d25d1ccca66d1e4e1e0dd177c8cb0bcb25a6e5b00d29c27c89241b6e3f97b87665bb41442a9d34d85db5792c8ac07c29f97caec323084e5d477b12cecc72d0acf138b86ecd6fcec8b813a0b545957b995a590a7b5f9f038a42b259df3067f325d59efa93d5c252e375853f51939ab062211a60a58f007b8ad2c4bd0063abb9cc8396b1cd15e61f027212f8d9484613521a1a1cd6c9ceb4964a6f634d41583a65269e074077ce5ce2d1ad77e7371a93107e6500fcaa76214cd98ae9602323963bab
                      else
                        0x42faee2769a99bc493c409239618a291da14441210dc5e64790d55427edcb187e9356bcd00671d75b5b66a443bd0ccaf16f3bcd313ee8320902ecdf1103496149994c893df251454b797a4b5ec2057371ead189db806673423f196ddadf13f26ce781b5d96a9e75b711bca866502b50f06bca42d31b8bd9def51e98a4c68d313d3bd72b61664ad3c07e18239b892572817263c28dcab2a34060e6ae8ad8c440c0a4f0dace5ee342d47a462ba6dfb63971d42a3528ee35d766586de95c31afb260827d8ae7598058d95408534a8f853de55d8b1732ee0fbafc4706aee97905661b3e73691487edce4929a7244648245931f2936b1644da41a11927712c7865d13ceda78b4f68fbcd69d112bd28869506a65846d1182bbe724f8abc47f2d3c0bedd329b315a185e79562137238c4c6e2d52beb68b7b77d744f4d2380009ec89a93018e6d9c34d
                  else
                    if c < 10 then
                      0xf1d9176c22654a1912bdc5ad91ae166eb97bab22d23f8b3037b82eb65dc884fbb6385a0e5abc82478ca3cedbe26e18ec5856a75c36ac0c8779d822a09ad63a393ba5ee4138c4d22242eae02d152d4a75a7460184638c3c6b3c133d160e71c6ea72a63cc9b4c1440a348bca07b60b909805c3558e8ecef81bc33b1b7a808214482412d5105d3e0d6e7e93d24265ca6a5fbbc15da1273420d44e05804a6ea8b9948b0e93ae47578af82aca2d2c536d557678ed1118720ec859cb2c9c5056b685425b832725d999e1cb70b7a018415aa48ef464b162dee1512f4a344644732b835110e70ecca95bdce126a1ba87f5ef46454577c739f8a99b358b369112a4e8ad489de2c45f07a187ba7678613f9692a300a83cac9bf2b18ee8029c8240a11ad02f9f66b391cb27e28bc80e315a461b8a53c1a722fbf1c35100b9d65286ed12732c3401fe41454
                    else
                      if c < 11 then
                        0x78104716205f897f247dfe6905616cb37d9bdf874d2cf6eaee4d0ed00c5f8e7453b9723a91e7111df7c78ba142950e9e7b13ad8860ba7414ebe76b091aac1e01b5ccd358025f1bdaf0ad7c02b7dbaed21d9baee0d1cd88203df4360b0e5601bc27892235130728b1b8b0bd14b88023277426ae39bba0b64151cc3b9c0433674748533595d30e4eca5ab7bc166265b20e58431802d44cdcd1eadef09fa37d409e0b872debb981b31674595420284ecdc85aeda64e104ee5c13e53f34dd569f6569d2d86496331611476d8739139911a4c32de84a84811e97455eba71261c41b237b791d6674b6e26a14329a506386e5ebb16f2560f9efa342ea15fc9b696c859068d8a0f70adac7f4cae73685e77bc4cc5f7c7c4ad85ad60750b787be65e9f22a42277bb32308e8e1a6b560b32572663b39529f8a4a9c8593427e30c5b6660def07758767718
                      else
                        0x983df642c50f7102b9c4a0692b0bb478a11f408f060a1674861249cb5cf70056b35d2acd0ed3e08e07c045aa8e11f0d401949c59a8b8979dddd07048b13d2ecbc7743b8512f04b49e95127857b8a4d1025b612573f0859e8f223762dc295117c6469eb22e1b1b16650efacb1da7393e6ca1009946ccec74eb1457742b1fb8e386caec4b4577cedb045fc27c14ae9aa97e040aae0aaf9adf30bddbe9c42e6d679f11839bd518db52272b4d39e8682638ec87a4a321e0190807a54ca27237b2e05ed4bdded26ebaa416fc0fec3bc527b22deb6b90d8ee07f2e04d3988d928f698e26ed038d44043b450e8a84ee47dea396cb089f6de2336686947d9962c071c13467580a8513e0fd9d0a0ebb8e0d55bfa02b3914cd68197340b85953b413040761304e49421a3a8583d68f7660a4c1a3ac084aa83a3152ac40b21566a67b080981873cfc2c900
              else
                if b < 2 then
                  if c < 5 then
                    if c < 2 then
                      if c < 1 then
                        0xd90128a9bba75455e03714858a61b348916212fe86144dc5994a71e9b0c0988df1af42275f186696c676a4f0f71884e2d81a5b610498d765df1e2829c2c0250f0df9ba33f7c694a7410bb27267f23199a58ce91ac3bc47f2347c7b7e420d1018d9584cc589daec28af9665fbdfa16431b135480075b14a83341c0b76bb16761539489569e067060999ba45a6c84683b04f604b247b5a4f1374b086008030ee34d93c34089559ac432c08110ea1f1239db9f2930a4ce0b547a58b48e6d873140e72939b749b2cbac7b525e71fd8ab7b12e1de667475c449a008ecac966d0e0d4541463b9ad5da6b02e3a3c5da774ebbb8c67702941293956abc9dbd2cb5ab01d20b2779139723590521d82e353c93c4522b52f762874e76f0b04346b5165ece6705332de979215ddbc904df2077adcf063c4216c0292ae612be7c930588ba26c963226916027
                      else
                        0x7b3c0aee2a06c8ec69c2e973243575968acaa8a6362cb18a3f5725750da90d60d13c7efcc43669b78b91b4edddb1a32bd1d5a1e374ecde218c4aadda2aee89edb78a94768a7cbd531cb9d843536d25856bc2b7674e4bc4770e85185bf8783a8907a318d5cae32e59ba3d68c1588b68b4275163823bc544b2910518a9d8f6c5b0773f34ed74a26a8d371618ae3146ada12efce8791ddfa23c69d5b1c6ee85ccf1d294663447aced83846b1ea8e1b3c93864ee96e16b7d3656178684d19ec190b3a348bb2b7b4e8e9828e2cca4056c2078941dda7a504b2e8ebe0eb4eb9b4296c3ccf1514f15a388df8c2a5f6889ea3f38b4372bc9a02b678812aaaf101ae2b813be1c88cb7c425d804a76f5a98095a41c661c885391714519e42b9d28a558c5a8e30757a5ed3a3593a83d60a2f25ab258d2cda4d156627de4a3cd37ea9b7c5a4b8f151ce1319
                    else
                      if c < 3 then
                        0xe319685cb24d687c6ef096270456186466279e28a795b9a0bf2093add4b5a09304a832f47948055c8511c1c3d0b27ee853c6d0c5a5e88124a4cf9cc27b7a8c764a6e8c662c2c5ebba1aef2cdd988ac4312b8c686431cc04ee166c24ab1590c9a31a46e873934306832e35cddbdc9cc1790bab48898ea11c96d26cc0f4cdd822419ab01f3da39919bb0ea5d5450717b90cf503b24c3c7e4e8248e111b11416633a10722b0f2341a4de2f6d0afa7bb9eebfa6700099c5be6840d4ad310aad885b92716aa89cde94d67151230e40f998026da803c43fa195b834d43c6caa82e5ac8161de10743529f124d2bbf9b25b280151f37bcb2fb16253c57095657b2d8c76369b5c0c37c9e9a7c23acf13dde49a089500e104d523a3af11852b87ce5999a34f23a01e4dbb6163e2448775bab0e58ed56efbce7a49290334ec95c5cc94834f59063ce6192a
                      else
                        if c < 4 then
                          0xda4b6ac1691b721f21b7b1120dea22770b0f7b0085dc006e1691f05dfee71279210b42ed10843293aeaa19b4323c716d5a4e852044a0db9b216ec26429ff1d4fa723b9f5f3e11a4600bb758b0aeb2d08138468f980697879f1b66bc42dcdf61cd37a1f35e403b291a5cd3555e845edeb28dfe65a84ba2cc191c62f51d00d3e1d641027328ed96319270da6c6cf026e2364ee3042b0c94b98a1c4b2ae58eeaf1592e69b4e95ab401fd1264fef083ccbb44d27559911ce62c5a8f4d039e86e59405510a5d547a797066d5ebb308f95cfcd92ae5e5682a6ad4f8381ec287c5910da57da3e2b588ca19f64fb0d688e9f86da6c0b9720a38d927e2da29e0de9c5ed7c8463c68744f2f7f32c2d096b1c713022d67ef7d69f2af3b6d4baed189685ed9b0d0203728c55a3529c2a0c2a60b3ccab1d31e939c570d3fbc248938db44d0f76c7a58c1be64
                        else
                          0x144c1b70911a542a6c3fc2581930c4a34672c315db394176ece4113ba6ddc138165520a35a7eea9d70da267dccddca85848aeebd979ac99446af4dcd0c1892106cad32a34b6d39327eab117b9c4fdf037861328add47d1e58f0a258760be0b9a20001c4345cd9dc56837c8e1b2d9601e5c1679247c34f59322f9e0e5b869908ca6599a8f527f3b85290852c6075e0ca2bcbdb780d0dfad9a45c39bf052cacfadabf2e44bc97a56168f8d707ecf152cd9c32aea6cdae4fa951157c6b065213b7891d33700fb286140bb144b78ec86894a3564457ddef114caba85092a1e31e0d0d0a3486c83b644c61833332ee73a4e395e37034e30a95950f34f875780884734f847eb359760d3c39d87a296e5731a57485c51a1d1b2d224d20dc93813516b8ae888192b52705009aee17063bc49dd068dd2bcca1131fe907fbf0026b0a561191483394159f
                  else
                    if c < 8 then
                      if c < 6 then
                        0xb556739c7798724391cd85cae760a90c8923d47ee92ac942861dcd825e94482f8aacd6bca61524b3c18ba8991d777b7d7a2c906858e611815618826be95fb759ea3e8c12041b3851fcab65e227169d129f06395e95407174df88853f650564f2887b244a19d153ce9ab07b7ddfea83c87f65e34910595ed7cf0906d805c6dd0ac29f70b30750418dcb91291e742f013193932a96558372ddae5b1431a2eb04566a6a9e0af688e6331f07a4c0d7a2e6085482517e7bae1af5eab14ad6a81eaa7d92c6be59646848df4a45ba4e9112c28422c574d0b18233b2505884cc33ba87b38a789b903ba4b41582ec1940e3947794546d7d673c661206720a9d32603ee9c6a89c311f1ab08f64fbb1f6039941ea497a396f5c9662a0e02c20522a402beb9aa7b98410c3b4cb38b10182379ed9a3ceedea43e76de4ba14c4e6c162e9167b38205025734d
                      else
                        if c < 7 then
                          0xd3090f605191307a6c9761c823a51a82b4db3427d3b1371b938cd90176ed08a6c66190cdd94051b979f00b64645d21ebaa65f757a785b6cdeee711d0be701e6e712e00897553174d0352d0b0f79e346b8621a54e0149ed19d882142278dc1d75467052c9a9957f889c7e92574e44b995f2ccd904d91958e100fdf2602b85c2d1ae8072f7c14f2f3693ce4d0f2964dbc01a048edbb6ee3f532bad0d240f73cff1eb8e360393ae788f6085ea425903b619767f36373333dbb847fcf3c91b1108b2807ec9f0ec20c81f2ad934b59701442e63739354d80604f6af54394f7936c1befa5ad28902250dcf978a8f7b721a81b3bc401a9c46a6df1736377a063dbe8b4e3ee34244ef0c3879679a7438e9017fa456803d9e16bc83075c2ae61106dc95fa2db06a6d56b90c30a443707b7c81afbb26611277a50a8d699e102d7e1aee69256ad9c9a874c
                        else
                          0x4cf6a77410d20618e6aede8cbcbe219427297d6113f30c07096b6e695e56a4a93baf4033134cfb9e0d773582acddeae3c92255c257089e7adda09369e2c34555f613eb0b518cc19f227a4b3b8bd2a731dded2ad16f7da05e5edf50e393c24c4b03c8391ea2b45b39283656f8230c1ddd9ec0654433676681cd630916f3d853bd5299f5d530ce9ba4c6da2b9283b2a2d33471f70505bc84d27cd17a98758515e6faf8a13b06803925a76e04459bdee4459650cc12e958210e81d4aa7a946884ce08c8120eb2f467127a5add5908681368beeb5635ae8a21f37b7db3f0641058213546938ba11ec27ab5cb2a1a6e4642b4a13eecdd77fcc61c98c7b837e358bb92b22d817b68dca1dbccfa9bf2d4946874394a5952390167b1e88081bca51e3a0093841ae8b8fba0bbcc7a2560e2141569dd9cc0b298c65d7a7342af5f340f7c592a4e85c8694
                    else
                      if c < 9 then
                        0x9e5e2eea855325e09945ea2d5557ea82c7ed0c1ca430f3ee644146d5565cdf982c098bd837ca5b3425365b9d984f9115da226d8df7818ea3a6c5391c3627f8ce7417836bf0cd95e74991033225008ba00940b9a3ba009233bc6fbd48fc0dcf1773676f68fbc5d9a7d6de9997990d87ba80dc4df504f132ec307a40a25d4d2cfe83a0e156c0b5111e8687af9e9854433c056c1f324dde9741d23fa638ac02c64c9a6cedfbf8d8924750e1f62f8dd870a4298a506c4ca942795c1363b8ece19581c7bd2da48d6af1b48d41bb3659949b331076ad2c658aeb9b6c8ca9654d20840947d79705314db6cadc885f4b961c2e671b55892060e02b410aaa33787427c76e620c90af1bc65905884a60a691738cd1bc4e2400bcf7727a4ec2dfb4c72d45d4e497ca402a6675fc01b98e4982b85cb68d4b8c73e20a94d42fc98276ca9ead28c03256642ba
                      else
                        if c < 10 then
                          0x5aba4ed37b88e7cdbcae01ec262096ba7aed7ea5dbb47cb3de8d4372b4db48f770568f040f056fdc242fa1d225423a86b15eb5918a253c760356b05ea481c22c98b9cf748de32ce37cae0b5d7bddaf665724562bd0d771a947fa7cae41d7605378e3dddb03bc14f6c931871b34092bbb9a16b020efd300368b348eab614ec86a6808d5d296a3dfe5eedc2d67dae1ea600d521c00c7ec56f4b52d82c6e4f36b8b67a446045f16236979c40fbce59d60a58b8124381abe55c501c06d4a9b879308698a75d515e0185412cea6712abaddb2ceb1484113bf4c4cb9899a48cf2ce04822434674d1c64f916debe4a0043a6c0508d437552e8f42ddad342b87c0c177b3b8e5457a98b075e588558c8dc25e4b00c139c453394d9aa53bc6ad6f30ed1812ae662e7b80cfc8e03705aac344b3a7cd8bc44f49e41004076f55c0c0c8461144ad646170054
                        else
                          0xe1cc43910a418cdcc29e31bac561718038753c03220b9e5e298d87ada84b4d7dd170d3ef5ee3a3e74720780c0da767cc4f38716c1ad3e0b6bc89783299f237884cc99967bc2cca9a7e513aa51cd57975e3c850a7dbbef1a84e7cc37c8438c2dc3812a89b9275b309f999a6760b4ab7cbb16f12a2b06636b474585c2a192c9f1c3679e5c6938c96b74b75395122803b40790436e9d72fc5e0965df539e7a38924e9254824280abe6a42121e2c1a4b79735c92804fc3534549470e499bcc448b0b4cd0f3074a6c0c3621994acf272096e21e38915aeb53c2063eba770e72ef9e320020a2c8b9f1d56cc5038c1cf6277cc3b51cc55ac11485565a3a9278389477cbab8bd62a94e0e658588ed99988ad7c22f5caa9b8ea45df5d5461b72be308b62b32ac0b6d06163031dd26e272c2332027850e3ebe326e31d423930ecccba72ee7cb9689e3eca
                else
                  if c < 5 then
                    if c < 2 then
                      if c < 1 then
                        0x6f6419148af49458d0daad2bee558c7adcc55a5e1b71f9fb6f1398e6070b02a41e326b5250d94d70c58280a61fb8980830c47a0a9f021300b71ee91609d593d99258d6119c597ea558b1ea745b0a60a1cca0e0dc277437e04e07e8d9a36e12103d9c9987b8e09125c86526f4844c1677874ec6ce97b3074f5063d36f5dd6632840b2aea2458bb5ecfe5e15855c29edf4aee253ddf4e001f3a1bea85c116d1c9852f97edaa39888c1a251b1234e4e8adb767fc1137e6cb565f0f366b2c94084dcdea312b6815c8aef06be0ea04445772ca5ca92a20fe52d2fc17a793e8047199d48c4778cc63c4bb027621448b2bf8b2fd575d589d13472ef1d13cf11d5076ac9055e744828d8b300cdcd6755d1a8513eb2eef56602dc5b5f891f1d22de4e20aa6b8e88d636b046d991a2fb453191f428e2d242f4133ebca76d7a7099e7a39ad0ee84d7a6cc8
                      else
                        0xbb818f91fc682715fbe68bfaec7df8bdf0d1a41b4c4818d83103b5117dd9c0a64e397349259c8abe69909dde9c0082d0d7bc500932e1ab80b58da154ac278cb6abd079be6a4ce06939ddd5d0bd51f11a1e0bba00cd6a1ed2c997acfb0c1bb1f269935dbcc5f5890baa4175e39b37a822fb2ac7c02196eb21a715392aa82a283b74206bc3b67ef1b177ed7df2c0c394805f855e8bab42d816528cd1a078b0365521ec10caeed96cdbad2aa97b8286ace848a60904898263015d0a7ef180df1d4b61bedc503d040745e650ae185806c95cd5ee440d1b95fbd80c94e9062cdf4dd215691e1524acd6ce9ea99aa7d17020292e2b921858295e8f21f2f2a8789e79bcfe6a5527012228fb6c52c12f71b73ad471dcf21a4da442799c842fcb3b383d73e259dfc4a2a3433f372a517b7c25f08f1d03e6862a14b8ce5ad9efa25436380caa474285c30
                    else
                      if c < 3 then
                        0xc5d19a60a3ee77363aecd7578a7f14a71d8c9fb12de2bd5dc4924696d939a632bc373b7abd15b3c8d9f1f1c87c753554b2e32000cb2fb8325286e2b146f8950b41d5b6ee6ac6a2e120abed25f4c91ca401516935a99dcbb4bab1dcd6c052b78a7724a9042e94021aa11a43ea5c0e2420566cbe8561a8f7a50d3c936091793a844275ff0e271c0b5a01a08b78b3925bb61b37faf04b22e1d2cc6aa6216e60b49910b1811ba601630d7f9ea42dee2109e5092c077b5a18a01054af5a626f438a508277455c98fc2a44e21e77736aa5de1dc26e728b2c520cd2d2205f4adc92e301f9cf98ac75ed457c2e43c4d30c92ae46b3ad213d53cff23b7197a4a9e5df09c1ae02bdc19dce3f037aeac2aa4c5a199461408ccb60f8ab835968c64ac353b3f2f11d5b2e808fadce03a259c197b51c5ddd62dde8a5db51d76915872962c49e73cf6d2913a6a
                      else
                        if c < 4 then
                          0xa8d1d6ee41e4ddc5371814521f5ad48c6661024d0f3c629ebe18d0ac2317120b5a6714ada85e154b1b5e5707072eea56b634d79e476f863bb8dd0b039a7d864aeed1747e61b1f05eb456cf26995909aec9a4849eef73b5cafa3ae53ec55164f120f98c2e13deb630605a27699e55cc42941bb830dcba405658285f260b639939a20cce4949d1ddbd9b7ad196fba166c46acb9f95dedd207663c73bc01a5a77c620d398aae0dfce536586f1b5fcc6d71ee7b507e7b521cae65051a825c0db087a0e89d8214091198cc742c96fba8a2db1c3ed9a52eeed31af304c0445b3370af36999d1595e3a321d65013f3aafe4694da81bb64978425ec700dc0033ed32e99105b5478635def62b0d594114564b6041d73d1de731079990d666ec82b3af28d575341bdeee295069dd6f76f9cf457b8902cdee221ccaae200bbe075bb281323919bf34c504b
                        else
                          0x7e1020e9a42683a74da3c5743f8a0c1044dc269dbb84f370464d9fb473d630fe9f0e5827ee91b963762d7108e41bb42b4562039b0e8a47b36d6b46070821a581f94733b2f7d95924bb299fdab7cf6b0eac7600f04275a28143d35af4b789c4561c3f245eed431697e6e8a851035c2fb02b13718cac651a570529f404f3ec00d3c440469ea6b1a516f897771de51cfe09cb544e4e7cc6d2d98169e5018a851a6b36ba99ed8b69248dcd528bdd752986addded7c3282badc3681c5d144e6972e857832a54ee8646137771e3b84370013c9f76c41c714ab85570a0f32a46291af10f2a87a80bb689c8d103392eccee8d8c060ca156204af958ddf2861466a66d500bce881cf02a102c29b5c47f05595837da2c0d428140ceb89930689f399b705e50f1c5b4b2d12419534c1b4a4229dd7c9b2326f80daa70c2f81fa7208d416d90f29bfa959d2b
                  else
                    if c < 7 then
                      if c < 6 then
                        0x2ec7a1a670c98c7417966b5d689c3688944c8fad2a49700aa71a80d8e5885441f3b77096c23586378d9af263da2855cf266a482174c5ae4577a58795612bc04dab90646248c64da9d591e2f002272af18b787ac6398c3244662c82fbb69a69bb95e3e9616d2da05671e0c14e4c786536320ace21b6d0330fd2ae9f29ea09eec7d122a916b8771e3b9de09cf7a7450cc6e1cb27276eed9249536770f169f59017ba78ead3cd52b22e194ea7450cd9e023d47afce31d9e225c4460e949aa329dba8863fbd3123b0a4a4b38f891378db4dde46acf77cdec922b7af76675e84f36089532cc917a77d150c3115d930d8c0635500e8aca7d6acf5a3c8ca2f7a9a6ce0acbf0b7493c94ededef93841f2f33cda81d8b128129e82cbc05ed4511c2d05edc98b98d1a9de57b6b6865256d62f0e2574727e5abca09ad5a76c84dbe7af0d85df08873b125a
                      else
                        0xc3c91762a0c50d040ad036073a619e78b7e128baed84b89cc93bc7398766d5960b2cad692b07a0ebcb5e08e45fd056146ad5952bcd8339a4833792960afce9b5de70ea82fa644a16a86ba0d2555eb6bd0fdab96f030214a332cc308f2445dec79b9929596a025cff083ddbea3a656850a7bb31c24c6ded2593c46269639380ccb5ea64a662d363dd9f2797515d46fd9b8c3416b2bc551c95b3a55534bd8530d9f725247d9d021ea92cde595f54bc5ef64cdc2c5f09b501ce9b522b084c6c856caada044a7decbf2ce3017e9e09d197bef02e4fb6c44e0f3b3a595c5721fb540c0ede24d4bb6091a930f340dd11c5277bed2217627ee2c8f1e85a01db764826eb00c51c7d9f4e9dab2c12860dfada0b5a94f0893c7ee76171d2743ca3d0d46a719714aa71d0d23ef803a26a69c03659dc2225ee37c350b88612ead49c97d22ccf189f66d90f4
                    else
                      if c < 8 then
                        0x807e752ee3606d34b00abdc11d963328034f18cd904f335bec1f15631c8d1da4d739650d3f2438927e22a06e74f14d16401df9a8f811f30dc98e01fb867466989bcd1c4742dde040d6a678088a78710d5b91dee1cde01f58e29e790b4705e84d70ab77f3ca919739dd4562cdac4c0ebfa171d35279412982ac902d2a8f2f62f2ad8a4cd7cdd56c2f53e1551a6dcb2d1e3ce3ec3060ad41590b7eaaa5f1ae0821d9e70411533a285ac0230de9b0008f477241e3a43b5a5a00ee2529d1ac85eab88a2b08acda8b846f2638add98e33f806c01840c9ead2ad1a9796b4f05d956b0d043520c971f76384b88d7272a76fc6d5f34e5cb5670a151b74d571b514b290d0da858a60934c2ebcf2a2d9ccb78ec518da23190f7ae7f16109349d8098e24930521b76e3b829be18ebd80e05805548c55cc370170961d1ad635a604f3ba0ba96ce05618ae99
                      else
                        if c < 9 then
                          0xe01b036bc4f246dcdbaf2e94e6e8ca89ebde862bc7e24410d560e8b74c8fbf5b764ac31d10540d261229ac41f6546b2f2f8e570064dd8b36a3d3250e5c68c5ca2a2c5bb9e2155c016445037d7172a25d7b339ede2eb43a017a9b4c56fbc795a6c9fad65145d979fee20b30ade8ab5bba8bebf1b80b6ad078c8488557073b4309cdd51447679b776a4a540ce910518d51b2e234979316a1cb3c6296d7590d08e272dc46fc68e437b3d75115316a7cc2b7384da888ddd1ecce5df9900cde4c269764a652d575e3a5785b6df64a949a79469514169b495cd0f99225ce985d57c85c1346af1090177c2d504cdf5c556790a812d3e30abe00e945d5cd9450d9902712a3546394def1eb4dc1e5dc52297392274c1ba3ac444228b2d3a3b90c942716ead79d22d2eaf584c778b52b4741edb09226c5a66761b57972a8316e492a8727cf3006ff367c6
                        else
                          0x54aee002466b54f96481c0c7bcea1756d80c943d3b3efe134445d6d12cac7a42c11837ae2004fb575b991f8205dfa9af18092a48c51d99d9ae3db5202a5eb45e1b2069c1d924aef892b10a0b4383503c0b4f04ca7907dfc526d0c0b21a2c7a5decf04d0986f0b7b03c730a426185ce812e964784e488f69f801f39b1fcd6d907210f03ae761211e1de9946c2a1cb9ba0db3e3b0a4a562ecde59d46b9b04d0f1798b652b007e63c2961f599f1511c80c2e6d28a0498209b4f5c14afc583988423a99f2911b2d4ef3594d000282ca25a093ee63cd2a9c63c0b8c426503605d69e6f7cec64db8828ea6431a51c755c34b274b43681c3762a1fedb9eee6cd9e2ac98b244e088b75d33a77796530e076936b734132804af478fb8be6398ea367c91a34a2adbd898f8227059c11370ddd5ddd729c365b12d2ccb33056a5b85a7ca9675e4801dc919a
            else
              if b < 4 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xe05f334f0c96099c368027abe63537eb60fdf7e7435ad53a55ece4d160e7052d34de70f1ad6b33fa2871ef32bce2e553593dfa320cce40a559636b27a7d4426a1c87d5ea7bbc6d8a67d00954232bc544f7722b73bb11d8a8553541bb4da0a2f4b9c2939a62bb9cb9fa502eab0b674c48bac56be2d4156759988cdbcb43c6124e101bb4b0bbdb1f244a894fef883a99f2e59ee35932d34125c1135065552c4df972114ac868d1618a53988eda91290e62834532a9db9c091aeed27aab00a1ec0e8a6c598bd4dd4e9cbf2b4d0d5a566a26b9a2135aba6b020d4e62f164549a869fb13512e8cc826eb0421a0d96d271b218f039e9bcdab7cb9dae967a6685252c86f06768e8f7580515b0b1e580354bb35791c38cad715e06e5930829b8fe87e9a8fa16dd4f254d81ad7bc97b637a38f1619a80bb90cd28bf0ee9cead4d7aaea8e3640b3400a1
                    else
                      0xb5c1d8d860a0cc9b0978731a46930e054ce739c2f87b655390aca5523adc3c3d12c09b468b98431379858f924e6796c18fa22c558935762b029543c00a8a9f4939b72df7295ab4b48d07f6a8237c751cae9615018b7b9bb0e8bc16ddac89a4262f708c6f71dcb48d3091c8ceb49231d905b716d1854eab375e30b7d6dbb0bcbc96d667498a2e37d5ae5fafbca3d0a639033ae737b1d90d1b1f45c3fb0ad181e6d525d4d4fae31803b07b5ac5ea4e90f00da23a86b04eec79679089e21b7798964e6c1e9d472ed34b44407b98e79d41d362220e3bee9bc2d24b11b66dfaba3d49e974bc65d94de1f054aa2fa97b9a3aad2ce17a36c8cf4f1704c14a36ef7dd8a46cf9022585d3802a8d71ae8c55e610b918caa195c3664eaa2a1d40786c1eddf6ed8ebad4ce33b05503a5339184fd47d7c15a9a0b1fd4a02fd12a20b43ab9ab4d6daef395ee1
                  else
                    if c < 3 then
                      0x1647d850e50c67621e4b834167a0aeeb41210cf1691ce9af8f77c13cf795bd47328e034f2edc397c1b045982c84538130839034cc1e125062b6284e506f6f03d004e64b5daba94ced6c38d45c138228ba8147f0deec01b3a938de01f0d956edb36c46cb56adc5e720d92fd7017a2fb6b1242af2f1be8934aed59dc4ee23bc4af36003e516db961ac231640a404753c3ce0412b4f101897265ae1492a36a64aed7431ba3465c0cf1c4d25a5e9dc1f0a6c210b1ea22f4680689587b392c6c147a838854f1faa8aa0d742a925381e9c7bec2a374a179b08ab1e0e3b438d1c2021436bb192bb6848c6d4dd86b5af1b023e2da6dee6b850d389d9b60604d18580b81c15c20775017dab1c662db88ebad59a1a82a6da63bcac39c41b461dfb42c8e7a2c52c999ae3d8281cd2194ba5a6f521a749ca8a807c745ba57b59103cd4ca8609a8b8b503292
                    else
                      0x73539424263c22522999e42fc7c529f2dede8c8e039d1247d67ea29dac2608855b1ba813dabef7870c399f940dd405e445d5df1c7df201d3b16c38f60811f4e05ca4da7d5718da08ae9994505d775d091ba719320d71fc3805dd19c14def16ce7e2050371dc666134c39bdf0e93876e5d2da804b9330157c2ad75ca12d221dc9a039617440f9f4726437b9c063d317bb9344c240f8c8ea36ea0cf193defce8541788ba9a53c6edd892162b4e64d5775d5909297c6638d0a453221912f47e600ae0c2f42071e64456194a08b80228ec385919ed61d0427e70b878afb4f8d342ece8a1a59a346df48c93a768bcf40e769ba27501da4e30a6332cd793ace9dd30b43138322895c399a64bad1790082d4337d693bb2c61295bef0ee22348d2292c2314d3295cec756a0b9b9f1936c52a9b13a96f3bc1894ab71ec87e44a92c649aaec45f1b8fd6e
                else
                  if c < 6 then
                    if c < 5 then
                      0xbd8305cc8cc6de77714dd6289b69d1ef5e11379af750772a5b8deab925c067c3a7c1cb81d92a80d841a2ca41baa934351b2cae50f1b3c1b4c9b28a0f3f69b53a51af8e0edb4d041372a312f0c55befa790267a85213631916e9e1b9627ca18937ec0648c5d590f7db3d9d2a38634f7f2dd9e1d4af292c351739a6a27b4406cd28f05e26745c74cd7c58ba2d81f0a0f394eec8c2c13c6dcf9496e8b95aa530f8a196435878344fe05a41ef7a39cb521b69331ae43b921cf84410ec6bababd1cecbd69f01e3a92e9e78a09ac3a40e1f849a5a064994e1dd5864741f1b7c118bcabb233912c053c16b4e768d4b135b58e61dc5e1bc34a19922734213bb4b4957bc903a8814869e4b16d736818154c6a130dcaac0c451055000a7a142ea5ae9abcb719507ce0ab0586617956d3bc9445349e37b85cdc9c59437bce096f5a29420d934c0bcd424ce
                    else
                      0x68305d6913ed1e71a664c1a96a93df0b3b20d202ec7aa6da9559f488a0c2b33ded2cea95c4ee4758b6685294b65b1a889dd759602ce8bdedaa948528191d931a3b4cad0a2cc148b0457a382e05699eea2f348be685e47cd36e5a6e7e228f11e62573924f8304623f1d179aaa4131dabcb53629c46e514888d5b185c8b97a9666a43760e5efb1b59c5136f2acf53f6d133ef1175f54188ac01100cdd09fb365c4f2374b0d8de752ac3cd86cacbe50ec06059f47aa6cb1e560aba0ea1b56d4538b8e2b51b9832638fc954781b65440ac36a265b0f9db39e6cbdd68a5cda39d41e94045f52529a95b5ef83766a50b1188a1b4e9667b5af29f4563389ddd4774c10865edf389edbbcafbaf2b5395b1a477a05fee911f76a9ebb51454623c82e7c20bb79349a66504d8de6b4a3ba7cd0eb3d1cbf74bc8125cdf0bf1c493bf0ec33f6c421cf6d48f2
                  else
                    if c < 7 then
                      0x2597e18a7682926ae1a00dbc1a387c69e70f27af23b61da6a50124e8ca85eb56ce1f9ad0882420bd1400e26ddeea65a371a7f48f2d9a01c9cdea7ea09bc278e2b725bdb65f20e88b45a3816124da1e6b3974be6be11bd02f645baf5acdd485de643b01d4ba6c8906764f658bd4a720903620ecef1cd4757b0da99d09deb4dc05253aced06350cd72d8159070fbda8517f0c8c42cf47a3ed9c6627f3bd60710b03946d239c06cf65a0a4141d1ef2ca0085084ddf08fab15111d0a7589aa96b0cac2d7d3296e17bc83677937e53e5660b4b93846e625e080fbc513e27d91911415c66405ba42a0f601b45502f258ab323a5ea4f35219f19ce1e583a6c5a0c42dbd21a3843722649f39c83e64865b074337cab306058bb9520482b2ca4e7c311c773de6c68bbc8aa28ad293bb92d5a3dac40c8614628cc813aff36c0c4a04053d7b5e7f7a3c38e
                    else
                      if c < 8 then
                        0x80e8f14c4eb806e3059cec1e8346de11a26874d8d245e8d2e2a3cb42512ca643793e329ac360aa9f93f72a732ce827249cf8d4956d40cb0c0b90edf384c796d36727cda3f83b5620c6de7674bbecb0316dae2e96bc73e8d59b58685759cda40eeefbe1dde3abc021293e0232e341d28f77e9b66ef11af66d56a89e2d8ceb6e9c14285d597662c8209b40d82cdb53798bbb8bdd9577c535d70723cb15a3cc8a2350af8ef0142a468105817800e4550d69820a3d9948734f4c4bd49c9c2fb316e1b43a54585e29ef1c4d55c08f810954232591dc76b05158419f58afc032477397b818739b0185d3a5264c52a4cedd5d11b335eb373f193789f846c8050b78cb394c65be8564e61eabc88deb3860ca5689b9ae6cbb1f07adef79d330fb0111184d1b9396e2a197a2aeb1c7331f700c1575d4f87a87c09755a76631c9af4d034c2c0c86fc49a5e
                      else
                        0x2e87808f59dd791c030b493b406e764203fbaa965b0daccab4112f20b172530f03224171b2736261c2d67c4874dc1ab1d4e2926b2b386c38f0ad314be5d45f8dc0982a2bf0aa292dce8cafa4a1a60dae58a5e66f8cb1a06f57549c15c955feafe0dc630e444d296563a730a0889abb428e62ed47b18275d45a21c9a4a5208503375578a9346e9aef36f24434eeaae401cf9dcce0cbd074fdf4dd65a2c2c4c9040b793e96b1ec093b1dca1ff1c1b484b31399d001229e8b281bafecaea8a5924c0a5ea56c932fbef95ff03d864b1a681700d695d2664514a0ca4b1146576c363a98c8572a8066e05cca373e56075acba27bac3cc3140a064855a30dc17e70152b8d0a7997443453121235d56cd9084b1dad398a9963ae2879d9d28ae1c5ac36ad3285aee34c050c372632bdde4527315167846a74b01d91c68646016ae03068fcdfee820d661
              else
                if b < 5 then
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0xeac123078d1f1dc86365daf8daf805466c1bb07e1933a39456b6165adb8859f10200c38c528aec1756dff32da9936464ad091ace20edac067051810d57b5b7663c880d5714bf85c58eac7374c9e4cfab2b974554446d8f4e8c768bba1461e7622e9442b51dc2a29d67ac6a90a4de59a78a8fb7b528a889c0a873fb730bd25addee1e856ea1ea170b40f6e229f06c1617b50dc406b8717b325c7f728aa08d294a10b800b8417637150993192f4c52b6961e0c1179c540a47a3c05dc98ccbb4cba89b64f7220599af5125ed25b84b5ca0e2aebd6045e2c8373268cf65af4f3bbb1f1715351f29763bb16a7802bf34f50afcabbabd9a44611b718e0e229d3bc6db925f87d14ed538a16b301ea641eaae17bce46c5ab9a1b9f89a66fa6cd67599c6182be314cf0b078ad0a0d631c72a102eabadcb5b1333f982ce25e30bf4779c59b3950ed567d4
                      else
                        0x721d375720670aa9a0bcdc314b2e288a685976ab36182dabd1ba0146bbdb6559078aaa499a747733a1a2e20012874018e392b1550cdbb5bec3e1547561e994afbae5e2a560664a69ef310879ae9553a046eba9aeb70c97c2805fcdd556923697d9a9c852dd41afa3704073d16387d56c57685d93044b9a7ad44ed4199bfbde642e6166e2a763cda13e31d13882c7a8152396e19d32ed2ae65042b9aeb0fd57eb8a43ca6b85815ecfc4937642055cc1e9795b85a44598f0734d2041956092c0c740e13386a2545aae9f262d4bc271f5d10565b3500706aa676cddce0d0981d73380c5ef11b918684d120da571905617839183e10454ba45c1c9ab2d5632917087ca59569b5de4b907d750cf19a2866a08b1b276486736a8711a509ac9cc43c0bca2f8f53dc32bd3963acc5c7c1914c16803de2526d625adf25e2520d0a38132f13573c17662a
                    else
                      if c < 3 then
                        0x4613f653138fc8fc04e2eb54e35e2f280cf985b45696a78bde4e12a9d8b137a120be483504304b25c933b9ea072c371ff0eb53efad72e8705cc1829665e0a26ca8867b3853ce0571d78a0467a535dae143bed1a24df438f3130b2eda04438be5ebbe2ce0b7503fb395a34a443f108d3d0b9c3043609cc54f0b0ca13e24fb62229d8c4316ce4bf1ac0dcaf28652ceab2175a924070e988c3a6523c53c7d654f58640228de3c346346262c0c17501595da8210fe00de23abde0a72c5f1ccc1b3d6c038d74332bc02278ee1834b3c6c123d6d343ab30b7ad9d21639864ed1787dc733216cefe8b2478c066f0f1650ef3849b25eeb7e01315d2b22671344d8a2dce37bc1626117e28959ee5430a2f09a04d92d41caf17bb1838cc3d6085f0ee0b749e2c252496922849367a3ad1e3502f7dd36d90c480ca230af2e820b9cb1182333b605cd5fcc3
                      else
                        0xbeff292278c8684b5d12b427bea7fbd0bf0d8cce18901b39b7669e986de57a3a5520ea0b6efe1cc5509d342ae9ec235528a952025ee680f2d9b6d1c86c91cd34cec7ab3f137589e22917de18de66d8fe818598724ca7970710ad3c06b8991373645af16d4955019662f00acaac584055b32d1345b36c85d807adacbaf44aabbaf8b9642365644f6fcf21ec664f6e03f1daf0638cc6f7c22eadb406acbc4331f3767ab31e2bab180c1862931ca3b89b491dd965413503127af755952e36498771063cd570b4fa3e9e97358421c309b91c5d7ca6064fc17a989f6e28d91bba3aa6c46104ea90f4c27316f09354e440468e534c2732e218adc30d86758e8c0022ec15821e2e2465b863f2c2e19f3f31af95c88190439d082b45f006a34c743b37689035460a2b7088b216b697d1e6ddb4b3a2aea5d822232d006ac008cea12d40cdd13dd681146
                  else
                    if c < 6 then
                      if c < 5 then
                        0x4a050c06420e0114e5dd530e8a2f2dc957b10954b2bb7120600bee3646283517107cdeb2e1e56345782edf4e3b6ac64db77e799f0dc1a882b6937967e7535c59f8dc9290ebdf169ceab5b2b1156cee96437522143c37c13a172fdf8a049627ec5fbe778125658b52019f5d896116b466d0a08ba7b9ba8ccacb30e57183a5b90a5f1efb96e65b8959c39857ca372881242c265953a9aaec13d37b9044d8970b35ecad71dd013c611f65da029e264e5c90f103c709968d1fe9cb4288c46a8201f6ceb159a6051eb607bb9b0c075e898b85a79eb449f5721a5bef017729e52b62f4a56c0a73cccbb12aaf37dab17a2ef9e46adc2e522c8bc9f7c0cec463766e06c8a3af79da123aa934772c812e1b153b4b37a967f3aa3251d1e50e24aa2c1ae6831f333b722da6a48b0f6db3566e065a24f46e81b52ab10b0d58b735606367daa061555879f11
                      else
                        0x7d9a31067d757a80b01e20d0bb630ccae3607779167264e91e6063b6966ecb8a9680b7422e10e10e86b6a512bacd86fa44417695d886b88ba8adb22d48ce148d4cc878a868ce7bef41513c01944821adecc2edc8d8d471e917f7de73ea7575961f5f1792e4192fc99170d406999ebacd42b6d334981ba436f2e921177e472446f5a0f022a2463580a52e55da18be24c830933b51bedae478581a9e60348b98e0eddf60e9eda70825e7655bbf6c651af29d2ae76d09777b63942a53aaddef890070aa1fa0179008de1bd83502864d7765a5a035a429bb537859ccf4ba43cfe50088581a1e172d73ef308eefca39d8678e98eaedf1d8a21244241571e5438a672d791637b9f460b73cd149f209f3d4410b8d2cb8225cf027cc5c51e2484198edaaabbc46ca07b6925566c42db87a97f7862789102725a9c4bc3d6aae5ab71d96ba487915dfbd0
                    else
                      if c < 7 then
                        0x4c4539937a480c6a4232e48eb2a5592589743b3e7a588d916d441e10aa507633a5ae0b83a69cac20a6e69f5f39271e8c56c691cd4092c3be28894a8fe391b96b83c539cf13c0112fd3ce254e7bb021640ad64e50efb4a235d8e1d7393a7baec858191694244fdb7f2985c4e72a450d68cec65ec4a1448604ed9d5db7b54678cde65f44471f9a7be271c8c3ae83a59ec1cd195ea9ac36c99c73a42d5d4c04447bc9cf215359b6f7686d0d8cc52390a1f55f35215b18651667a663e18780689dc0d910b63e37305c0a60370e84ab8827d2956058a2154f7f308a45c0420ee3e9f7674b9059ccba63d584ee6c7d4d7c5b5ee6294059d8e4db5da476a21672f39fc69a1c5352b4e062ad1ed3567acd4642d4750f590b36da0cc9340dc41e4c556399f1a381d31be6259e0edc5c5d38dda63f0ec825589b9c510ac23b298783a27f4f2f5fbb0ddd2
                      else
                        0x9351fa93bd252172c14b43d111b52ca9f6f651e3c624f0511770eb60d9dc96f3c871791dae2c21c5a6fcd4798badf4a2e3b5d47241cc0b485dc6414ca41edc2cc72a739076594d0a1eb0db1f166deda49984f25960c6854cddb3dcfa7becea1394e474e4f09caaed0c2e81598229bc82b9ebe7319d19a135b031a59e9ca454d42b0ba5ea9a5e9a2d39833a85ac980a758b46361499e0146331a2a3ea2fa07681a82c14a4a1f382571298cd58bedb0ad445486b5215a0ea0790ba2d9252bdcd91e7608a1c985871d15dbc173881758b6e0da16c3170962db041cc6454f53c9735776ae135c9ce591ba89a0703a22c95eb8f38212f4cc073701e6a84db35f09fd626d06da78986f485de3147ea1949a0de4c482139a07a5764c0e4433810c0827b48a7034fca2f4f3445f14c1ff016650f295b7237a4434ad62895354b8ad7560dd99cf19e1c9
                else
                  if c < 3 then
                    if c < 1 then
                      0x465d8b2932cbe3630b426c9f83b971e63637b6aa9fade2b95611ac4502d32e64838148ab136d7b5dbec6b630079993bc906eb2f2d42d0e089aaa3b2db5cbb1ef495888435c589ce3d5f98a336d218c9e09663a577840b6f1d0c76af5962a5530b5b6146e63fa8b5a3c62f2cf7c29c4aca19cc65054187a6560db09ed0e44c95ba5dbc2c8d71d3ad2cc23efa61229ce0974745fd9ed037917e5f13269bc15c48a7394cfc17b0e1a2c08ddc26c6cd1a53222d1d6a0ca08b12d373968d4cf903ddb525acbe4f6f19c36e97c116b175c45ab114123aa26dc184c295da23158edde9c5543132de75564e0d76979362fbd6cf46f5dc196d75c83b30bf0a9c28d7c8661d8bbdeda80a54d3739f2c98a2ad4134d0e5a6b8feeda596c7aea90d4026e9862dc8f29b9b831aeb1a3c56a90d31511d1c6d6e43cb5dc9a65a8862cd0a06c9e59b95bcc5a4d4
                    else
                      if c < 2 then
                        0xeab597c2e24ca3104dd1193659ea0f6a7c32813c9c44a6f58abe54e6fe2a914f189390e93c40bce7b61613877465a6bba2000454a586f3c2af972dc1783a1d071cef0867a40ef721792eecb67848760b0703277c91c341935d36643a10b8c4c4c2e9e95348c94c5411e6d659ccd3217ef3a25e1eb97f5c1b69705f9262cf793aadb1445cd533724cf205029e87102bee64cb02ad3967c9692bc2bb1a4315881e771969d0b8eecf03bcb5340a2831280612ce6f2e2d1f15e47822c57c54118d7bb8c9adaf85a45e85574c5432424c87801149c98dec5826b7547d473ac4fb5bceba80f1b0ecc748c2c6257e15c173bb3156229c3b2b96b3be08f3114f5a92e7345cfacec7f3787ecb12069f6ce7c8230647ebbbf997b16a237094097a544a17227202a8c0ed15239c83a53d9566036505852d8cfb817783e709f26def2073d3bcc3a0a258a2a
                      else
                        0x82380015b16d9f6b6cb6f6346fc35c252af65776e086ed6b7e167661c21f228a8795a63245d4d1c0f82615edc20619bcdd4127a879612d8dedcc2164c096e1d93f31c671424330072203315a928253a7158c212824f9ab506d72bc082d824b7ae30dc37f45e2d92c530de9ca0b91d4b96cab0d754f0a6bb75ecd814cd65b20ce6ed93943047b74401a116a72014f724dd10bdad1a215d051f5c93a46ce2f073650053c23e7971c0237a9e351db77ac7a620c099bb83f39e85857997b808aec57e420f149ab316b87457b1f3b5b990f124648689de334e3b720111d559e2e4ca4fb1ce948eace0010e1d977c3308a17a2ae088c18ece84278929360fbc1b08e518eb3daf5a98e83a00e7a4e76bd07e73e51c1221310425e9fc9dcd83a867d7689bf82b5458a01d1982461dd3a99b63711d90e8b386de17539d12a36c979e6a7c45e10696062f
                  else
                    if c < 5 then
                      if c < 4 then
                        0x3d37fca237deacbbe3de094d43ceca4384b778c6e33843a219a50ff1b79f6d15d935731cd1454cbd80748b9abca1f5d1a54d1310eb8c4ae0c540cb7be16748db917ab334ad5314390f3eae61e1f62601d624ef06c4741fa67de2eea881015cef233e410ce8d8b99a56dad1f29cf861df48e5034a150dd91f5f4c86a4924534b80d60163134eaf36bb649e1f54b3637e93b7e10784f2c0ecab8d54e44e9e817f3452908382ab54601c97d08e31bb1055b8ae74c5b74bd9d37a42bd2bcf31dbcce759376e2e8539634d460feec7e00a78b4f2248522f1f3272a136f0ae95efaee2e12150d8096ce530245eb41c2db8be99a1a0077153f6c04c5170650c70665428500f81bb8248d81e44d2fa6756d37a4e363a876da99f01e4a12700058159e34a45e35488769b047b2a9a645f3de82cc8a82dd4c655d4065fa8a251386e32211e22cfa208d4b
                      else
                        0x707b89e36ca17281e0b2e93733b8caf2f2f647bc104218d8b8985f9b646c1cc32ca8a05198d819eb72f9c0b7ae46ccc376a841345a70266075d45967e3b0763615faa00ca000959b26a8102cfbdaceacce4317a38f92f6cc9371f13077ef73dfa961c6ac445f5f2283b26741038b2f5f886165d5192f36df4dbc43544f3a734f3c7c43eb832259008a69416df94e8147ad8b4f088393b8cce635506faa30a6b615e0d750a16d019f58061951981c985cb655ff0fe61899d2ebdd3ae7ef0b74fb9a4bd20e5e4685426b1d0a629910d009839ccc0d59115edcd0c9352779c9744155c4dc366a5ba165061aae4c11d9342145a8a74d6162d33cac479683473e4362916adf407a00d7ac3b646950d7e9d6eaeed8f16f5c4ede8ddb22721aed09b0586030d0d994fabdc8df9567f058d14f9a26ddcf5583b4f8f99ac9b2d754711e18e055f3a294e
                    else
                      if c < 6 then
                        0xd460a16cb8c32aca7b475432cb3be9676b4b393e4095fc47426c66df5d2382784df1eaed53827004ad152207f30e1ab40b1c5736ae4b8d11c2bf37f0afc99875f5b3d75a7150a43206a6686b3748db8d6b7b57abd80310ba5a40f05e268b4975d38aa49bca48b17531480d498e0be58c227499c8a4d8cef9219a0cdaecf206dd9e776c84443b9259b177c1572489ca8495438174fc959b8a2b5f13c3ca0a44a47a12e246707c6dd8294ec459860e8883554685bab8f18aca732481ece41078c4b09c5737c6a38c50f85bb660245b8aec6af082c44d2c1d7189776291b9b89ae4176cfb423a1d74ee56a922478c43b377c2e86268229c3c2869b43c13de973bed434ac8a693510a80b849453627226dfbafdc73034974f3b049e6f2b7bb9fb1054eb866d2fe2614cba52a730d09429225e9ac213765c86e2feed2dfbf68e7f02e0ca586e92c4
                      else
                        0xa124a8736723a2482a4121d9bc287a828d6c4873052904a4bb86957e7075a96b4d25a470f0637805a5452c9493e77e6462048e1eb030726ce4a837562c49c17290a88a3664991925f1c1412e706ead690fe61d9dac3c76807e3b689d47f2588e2522bb5647e84f3790c59e2d0fa29c8d2658857e0697b9f589d7d57f4c46a98e5fba387442cd962512ccacb4cea8f82c48d5526d4f07c2dd2388758ceced3c0cf889284c13c5ad87c5d88d6e8a3bb565a37112657bc2c6714d3b5ee04ea13bd6eea1eadf74624f32d29f1e6b76dbda51a48fc73205d0d9b53800b63f4dd5518039b17ceec9f2b89329c28a66e8d13b111c32c2a4dd24a758657426c5d6cce6155eb1a8eced32f4d6ca9c0ceca25fe3c68d82973773269304d28d6b63f9d0d79708b15260e52aec140f61a8e03ca574d63bab4db2b933a02fb5609f4aac518f46144c825edce
          else
            if b < 9 then
              if b < 7 then
                if c < 3 then
                  if c < 1 then
                    0xe0410b57919f5921e93a1b1da4c650f21b891ce64d64799b629353a0338f7174c5949ca37ad957d422ba8af45497ca4fdf02cd97cdd592770576938d96a8d03f0bcf3e188609aebc3d430e161a12404971e0885be5c921d4dbd7d6acf3a196a2c087b1134d069d325ee0b2292016457d1cbbba390e720db1e585c9a2f638b9204a565ec06fa50db8def6d752c3bd49b908573cabac0e9e0ec53deaef2b7a188e80a67d9728bcf8dd3c92823a9191e4f584069916332e84a49df4c8c3a515c8dca9314ba78a0399b0d21edab7c5e9ccaeec604b1dd40761320ac1e6509e1b098f069759dbe5ae531ec68a738a203b6132e5f7c2cd09c77dd337de68f4aa46b44e8a5d952e329fb09a638afc40800cee7098786bf18e1aa7ac5767ee3e421f31235846396afd3c510d540c086d44d7932e3a1ba64a0494d86ef091b542d93089a59786dd53055
                  else
                    if c < 2 then
                      0x70600ce68d474b6459d6f14e73a3179a2927b9d0d506f3cb064634a63e70720bad7a68f578ee4d65e65c15b1c7ea9e2ac91c176274423b529886126420c2791d7c33cbb90f6648b6b703934749f6632a6335b4dd86299666671a5567cea8b246e227211b3d76005405b81e19d7414d4e545a21f88fef7740657d36ed93abb374053c2842635e946f8b02c3683c4ed5581a1bccd38e8ed05d14cb314a3129385df3a7d76d95f0dbb896ba407578df1f58a0986432c248500056469f65b9c816cf0534b678b3523b8b8de0297ac8cd4335ac710f71c85c529a5077797db7c884c7037f75d4633d4514d5eab25cdc519bdcc05cd94d6d90f00f20a4f05799a0079d0f1328edb01290a50728510cc4a025518c121ccaac32fb79798067cac44f38eb01fd8cbba5e4b084b058feddac4a7ad0bd2529b72026e05063a8f42e72326a506b959c24d15
                    else
                      0x3e27e6115ad83528590b5e4ab78d65706a7b9a084e157863178c09d64cfa8764e8c5ce8e60ab1ba37484f396d5c5d7ec13c6b3053c919220083acc8574ac1f86459c74296f4c6bfad917c96da9366cadd0338d55f0bbe146234869a243f14cf28e1183f0da431e2cb02279cd1ab6283f3b926275584ec1b415bcee3db0cf078ce87910c27a382ba6215e9a7bc6d6468e3c60b74c9731cc9b9a15c02ce1582d619d638da87556de8f4c84a9d6c99798d22dd95627d553cbe7ba271398b47b591abf481b85bdfa335184929b93afc8ea9026cb0ca8484d0356551966b1b395d0d6e810c1fb43c0bc055c8f2c771d7a4d49b5a188f1cab8854a2b71058cd6d35a8d8a8f4d1925ca2b490abf038fbd68173ca190f4cd9723a6e4de9b8068d7c958ea94878adc292072944810b8ea3a2d62bd89d21a51cbf1157569d0d7840a13b8a7faa85c26a96
                else
                  if c < 4 then
                    0x410381671ef88050f26b24a1d296cb18e19c875a4ed52f05d74da0320c16cde77ac6e804dde7fb9cb0750d52d01bc4f8df934e934bb1c8fbcf34d4d39eb948203b1c7cfd1bbe8d8d512bafa863dc8b49adeaf5a9db833b1a51f2c2ab538f7cb0dda1932e75993dda09bac3ac831d0ff33277792bd9b2d15bcb259ac969874c67854930dae10705900931eaf2134573806cc65042ee9c0368d29b9160a6eca847479fdd3bba366c954e3470b3bf08816c96437b0129544b03bba00ae0d7d692ed56b25ab966ef921c408ce33548b579c6381a4562cf5ef35181a9cb76a4646ccd5ca6b22a321091834eb5395f0a9cf9e5e2d559a20c2128e4c9218a54333eb8dbb913250068c563009dd61b0d04ecf345dc46226d3b188a7340f796e136c9e2993d95d93c840963a2f2b84adfb944219b0d46f1b51b27a12755936414d681061d5c0f556e980
                  else
                    if c < 5 then
                      0x713215641b6c751268b4096b287ea289ae3c19274bab568ca2690e1cbb7c18c90ea621a9416b8d847080992d7935d0520d53a494e91f8a13f8ec1cb09c195239824b38865c1565b8a1a3c118e9346148445fb34085d7842284418a961718f48c7c7441ab9d4206c3776a4bc250c42ddeec60cecb2f848c8fd72a0e0965f0130b2c16411ab540d288f869cc85420aaeba786a1293369e283cda59c0fc656ac826b08b50bbe83f674c0859cb83bae5533dea643466521edf078df132e28cf29ba273185f1b93f02939da5bc6914eba42e8b3a84caac721c911242c0755d3282f64448a5540ef7bd1d014db55d06c6eeae3062341108f1b0dc415aba6d86098b63b391fe6a03ca9f12d688ac6ae15970e1ab19ec04552fcfb465d51b2f406a7221915df1e3ebd3364f3a88b78b7500a688b7a3780c6983a312bf30c9fa514462ea7853a074ed21
                    else
                      0xf32b9bbe337816903ccb81ed3b360765030e8d7c4ee8242743b880320d6ae87ec7e6442c570ab38df04de2fd87e619cd2422f18b3071e90876429eb53437fad763dead66b13e1a986014158d28cba239c3dd2258863ee9c92235b1bd199f5efa794ced545c92da841bded5a10f8960070a8517999ab9368f081548a8459ecce843e736bb47242156fd905c7db8e434c1b9518ca699fbb8800534e6aeda3254879c383b1c6b7c7b6a9153c4221b620f102dc0f48052c311d3a72729dca9c8a752d98b0adaa15d95452f55d8ad8d84f26994ba5692b6a769f9634db88f9d11881ceade626ec9c02b3082fb3e2d644fc8b33ce51250a339b3a542d00012111b8ce35d2fae9d90696c055f754c91b010ca2e9e43bd8cac3ab0938ea6b396e431a2a11d30f64fb4b3c58746bafdc2cf52cecb22f1bb66e87f1197bb405e7e16862c7efb2f2209b73
              else
                if b < 8 then
                  if c < 2 then
                    if c < 1 then
                      0x5719dd65c446882d09379134902cea891eeeaba79faae7b70ba034b715bc054b93493130173d8f28e3e366933352f3e7252759d6275f5d925fc2a7a30706b15523e206109d670d44964d1122194d3d541fb77ef8972a08e2d0d070bb577badaf6192f372376800a98f8de906d0b0709f817123a6a128cd629d8587465f08e3021f3ef1574d5b376024146965350d23ce970107605456676c153246516a2701c893c85d37ef40a1f935658ec4946c73912fa4553a3ee81ebf0badab65c535feaa2912663cfb614182563af46446f98035a45c1b80cb8b60e1499a12ab3017f2d7285011e127cef03b39efe67c005d97034d89176d691f0b24f50668f50fc653ddc0489850c227c3b159c743d356b9d42696289585b5b71453972e5362a562f7379a78484475e5e90cb8a87529dbb8bca30c1dd3097c3f31853c03673d981f2174e598d062e42
                    else
                      0xe10e0e8fa262b96c7646e12a03b986ef6329c93b9869d524ec60a2b3b2694b2702c70528d589ef290508c57773acd7e6af5115e440f3e8b16cde2c8e25ad053e2ab51b9bd08da3f4459ef3dd1d112094df47a3241de1afc458b571eef4794b40db8559a75374d91ded01750c1b63ed15e9ea72da6bdc6e2e9af2d72f76462ce95525000815520a2862f29d280ba3115eeb5dc5c885a3009df9ef7bde4e62476992f51a6e59389165d2322953376cd5d4e2ef1060bd89a418ca9f6499d6148e034ca22a45c2155d4eddf2b9c2cc33d3b554f705350fbcf85e86eac1677a4edce473c5b80879c738d775eb12f8efee47cf1d0ae97aa3e25550da7e55a04ed30fbeb58d38f84601ee07bd43b1b491d859180a2328ccaa9e110f7471da2be8ba5bbb7dd07c4b8c72b8fc1981ec32a12ced09b5853c421e12c994491139a7c85fa9e596b1eb864e5
                  else
                    if c < 3 then
                      0x2829ac0182cc018cb0b0d6920eeb2b266c8a1cda40ae6597003aa6d9c951825239338b16ca8ef9a88c1ac004f017b00768633c52cb082713c14a48add8d79631d38006df0d0e89dc331ee31ad0db33ad8c12dc1302bf14e7510447c5d85b484bda9c2f7669b92c15ae6e6d76687369937ad87bc0b6751ccf70bdd0a140375280953b52b6a5ef2ed32b2046f3f2b8aeaad28f32139921194f0097287a509cc9093a9869b016de5a468a5856118d18e70e0e81fb0d8ad89e31cd2d8c59c6d91d9f3dfd762f844fe34a51503c51e45167d8065941d2098343978221485ca91df02aa84cf89f72101fe0f9ed8150849efab39746c1383cfbdfa9ad0a9bb728a77b5c89f1d16d5abb8cd0211d9cbd98018ee70842cdd10647b68896d71509487db7ea8577ee32790eb241074b29fc34cbd793a7f0c6f0639570108f3e3258f03aa9aa3a8720dfdef
                    else
                      if c < 4 then
                        0x84148cac7b0a8d04172528bac927e8e6b3404ab5c130ef3254b8f49740d98dfafb0875c5c71142669c409959ec89f307deee414d57715c1d860fbf2db01955c010f3a960145529393591e7eac476e47c0438fa34c78b19d0825e5ee0cf9abefb4516e8667623775842ad80fce9feb542c45b6986f6bd5849f0d984a0c486a81ec02dfcd9861b2daaedf6c457f82712a97346283045d818e9a8c4e0ec84ee5bc379f8b9a756cad65bca9020bdd53778c7f241556028b152d15952b84bc24a9a278fc89a945e9e4f9711bcfb4a3447f3594321d57142e34ea2112c1f4446013dc5c3d4d3918d31af25a1d5adb5705562990ad666ec6ad27a014aeccdeb15a80eb6e4c4c375b521c9a525c6c6f23ac06335aa227802b92d50a8fa161901ca04c34375f307a7c11abf4d79d611652ac04b251a34cac7a33ba570b29cbc05ac8ab15701203094f2d
                      else
                        0x523d53e0e4f09d54d4b92b282d6efb43b775ae429a89950356359d54121f82d3b00e43565c4208d4509e8f0c6fd0a10b0d459fa3c05b45da0decf9c59f9693c06bc1ac6b91aab0a032b5e009b29fe1e381ad21b0b980495ac499ef5165e13335956151b13ea6d04823e8b93081ef0c423c6be0863c25dda262fcd6995b1f391e45efc670d7c5579d51123516d71a1cba6ea0c531105c58a00e81a4b1732276b66f2e3e60d79a6e3306530b9f4900d9b96c90e35d7d413c2c5937aa4cb011961d4cc7ce538a8a98f0757134567291139a200af11c8abf7edd573731cb79b90b81d75a438370cddbb8f0ea1a525c894994d892f41597205ad51871b05da952f8705d2fe27728e31533a1f7a1ee6ec775ac6af2d887af332824ed30dd374a1725e04091a7485d671084c285aeaf5b63bb6cf541556749db14c2c4401387a346e93cecc61327640
                else
                  if c < 2 then
                    if c < 1 then
                      0x7a9e7c47b8e2bbb6e5340db1ea5bd9e44cb35f86d520b5e2ca3d624137d624fa955b8b809d53c432a0401a736eec6082b4b84099176901dd2c602a6ff1c417b2e0b8b5052f94f1c026458c5a48c958d92b11516525a0b202c94271135391984de8b2ef94d17296ca29b1bef7363d8b36a54890f36545fdee29c4a5c3386f60885bf06cf0beeb679972b5292dd80e3b1cf3945e4615c1133bf941f85e054558cfa7da857b521b58815e50979617ae68ba1698567693725ccf01c05fbda59f96ae8b029b3257ee01296660d2d6cdc2da94f303c76da26559e4553842d313238c91d8d0b329cf2e00f347068a3d9ca9b148123eb98b62d93c0e190339d3aec81d7d7aa1b70b3ad390579f3116d9d88e351a0ab7317948eb1012b68f0c665115e3a8cb2ce193a6f5854c2bc3512d0722745326a400ae4e84ca4a1123f4e2c5a4f0ccc28d66b966c
                    else
                      0x7271bbae496dd86d68d4852dee23cc32e40b30b5a3f32393051bdbe2fe059f10c181521db3b0a2e018e08554d20fad24dab7801f861580cf24679f0d030dc54754c5a4c5d3730b328668b8bf7c99ed6c841bcc5497bedc0d2b8f4d65a08dc5052371b11d23499af0f1b58edba49d10ce71d93b06334da15c32e94a10a1a349f549e497fcd124baac65054c1e2b10d9de957914bd764dc9f07406c080d3011117188146692bf3362bc10e0d6805032e757a2de4186833dd53189342ad05536b54aa9e516695a4a42a9e351258beaa918ac7740c7ce85fc75736f5991b706ebe23f6c1a085b56429c4a6b004394b66ae8a484bc8b1f4cd56e9dff16b2eec218e3e6096c1852689499aa331a05f79e9d210470a8404b19c88a04732446814a149b2e1073238e6b6bf39d8a295ef4fba340f56021c39846d7525187e251a25dc6019d0ad39fb5c9
                  else
                    if c < 3 then
                      0x8eac5916660d52f0a3b9e2d3c7be1213cb336ab1509e92506926d1cbbf0838274c41e86c9b0824767a2c85019592df216e213c9e28a0754f18b2ee4e40dddbb653b9e6d20b48bcd1b893f84e51e7458c1a8fb01538e74de7accee79a0aec719fad662d10f2381cd5c656ce313a685a1cebc0861b64901c82a2b09da8945b1cc60becc9e531a154c411a6451e362b1e376c8618a862027fcb765cbf15becd550c13691f12ef346c215168e02e25a30b797bdfa5a96d1820c8666ea2b56021c43b2f484acd480f5a3273e5f1f04d5af4db04e758695b4d08a15a5da52f20e8210572e5c701c1ebbb660da1669085cba16f78d4e4e4b6dde9a7f3ce396fe0f698b6edccb43d851c7745f1ca3bd1ee356e147a9134c8a76ae02a9c8ae442c316cda72103e73ce52be6c319c060477d357a2b9e39bb2b33c98e196e90f2268663eb050d6a58abe31
                    else
                      0x967e97739e820eb2a8ab3c79bee321d492584b1de2b8379a273bfcb33da67ce0b4129bf63a5dd5e706d45ca75a22e07225db7a5a279cb643ca1593536140743344ed3f069f7a7b0ebf4aa26ada67751606f2583872e539771f14087e605a5d1b1d3d141827e35c0caa3374473bb2b0a642e92fc7842d3c14e68c7804f60ae0211e849c9bc14cc6d8dae8598b155ac7a4cd297801e5d32d5edb3152a1c5e0605a51a59bcd47820a76eab51395f3fa22e17074f0aa5001c830aee035140d9b70eb322a421b8c1cb609e26e84cdd1698f58846c9ddb57d4998228913412a858b6ad7b4b7310f1e9f9eac2f2ce591c221ed702e88289ff0747c2d82766b30af79b06eb653ad75758c2f4c9285fe36e69d83cda54f7773cfa9f412cdb3ccdb5cf2e13d2a6cb3f1f22714369e17e2c52a038c12eb25f0d035aeaca67b3232b11ddc95c100ae152cb5
            else
              if b < 10 then
                if c < 1 then
                  0x1d7ec3b29100798301a5dbed3d4771944b02e40e36f0c78c90a775b109ee085e1c0b602eab95ce5683ca6ca2cc3dc96756f9e3a9f46e3c8dc7570ccc016c49c8b97ccea0a0dc3eab3ea6e0f3959ee0349c064ee3d35cb5ef278ff06547c0c3a0535132805972d0dd74079aee75c73634abdd649af3121460378ab2e87076cb1e4e420a76759e24eb54acf06e90424e8aad923619f6b2a97ac9ecf00e2999015b734e85835e0bb6cc44b89ec04892054ebbc5654c8a434e797c31e9f55678b9f096c2dce5fa964b762995579f2f48ed67b0a6d5f362e093ad30bbb916b41668f800641211067414c2b6e4c09420d486864c70b22c89dade24e53511903ed26701cb9048d37619c4033c11c08cc04dc9a382ab9a91333f10e22d6e9b51d1f0a9de84471f62aad62f3ecb91624f79dea992c3039507cab88b2c1b60d64d03d2d62bf8f391714e2
                else
                  if c < 2 then
                    0x5d40bb5884155b0ea190826989f9c9ad744bee6e586229cfe1f7efea109f5019600aebc361a2752e9bf022ab2c093873d9bb0c9886e0ea77ecf2e0737f997b8dc512f35d0d1ad82c955bf5b93a4c7c864d61c7afcc6bf07b2d887d965ae63edd5945f3abbf301fbb88470f2ca2c724e80bc020386386bab4a3a01319c4e7e100a48dc9c025a0e45ec463312a9bcb7a1f453aea4b081a6cfdc42c5c9bcd5a9bee7bea6e881d0000968f7998e7c51883012b1c58a6212c1a0dccd3cdc6561d94c4cc93104ca35de5153054ad325e155e5a4a9a64b1ec34983323ae2e4bce217de5359b5cec61fe38f187a775eec204542f4e970af22e53c90493cbb835664d3681d12258da686a5b1a1ce878459b63b01d861e0cebd461fbe58328d6e005796e166eadea635102e42a1e4ec3d22a18cd6a3d94cb98f6e1349dca8629b30a0fa3adf064f83c8ec
                  else
                    0x639bf40938a38d936dccf8e41a111b05110bb52d325755abf3092c7d61a406629c2ab681edb32d63abab6ea763459e2d8e1c9289f784d5aac418d61a927e897a1e438f32f1e54be68b494048b0ac38fb2a462878e8edcbeac218b6d8e7e1b8bc99865d9e084b01c8d0a916a29565e325542802e21bdd95c10b29a6054b402213392ef24e23c2bc542be3ab72d2d55a6ea4408221b7ec96d3733452d3beb0811ade37143e314a09900e229baaf9353aa558d947c46ea7d51b542db514fa621ba94501627cbc90a0320c4d8245764f3a385e4002d165212ae1813cb324c55fedfaf11eee0e59e2a7de73a7b41b34d4d65c8ca44299524ce73563d2b5b6ef687980fdd9c26c35039a6cc07dcf481ea28bb8b8c239bc869a75046501b1c1080e908999bde7a763a14159e0a9f55ca049f5d2a991148eef93c4e95f7c90688640adabdb64055a0d3
              else
                if b < 11 then
                  if c < 1 then
                    0x1670ce5cbb13e2633b1a9efc616c3801a18f1591342e7715029ee9c3adb83a422e80cb1f3707ea536dee02d41a6673834495b0462182d332c6736e32da434a75b772b2e157947aaf4eca9be0bf391667270c3b3a16920048f5da0a6e1738f1de388bca2363b0206b1613263c90e1cdc9e27252878ab631fbc8aeb14aac35c084d6bc6328185d257f5713c2b64e7b7e95a473455785130ce691cb921d3c3eda991b74160e0bb620351e0d589950a8aa63b908f4a50cc865f1c49413c050eaa110a06411948976af90558b265a1695ac5e02d09baa49180eeabfa37cadd44ec18d4925c11a5386b5561c0115374068604c87843a494c42b12f247b779233b9e32ba3e28df1fa79c98e66fd0942b25f797e9d87606f1712cbc32a730965e1b5db9e2d2dd3e959f0971d13110145622ac99d908390b08a7ce9d5a9aedd107b300461132368baaf4
                  else
                    0xa9891a96f7a88af82323574b6015a3d95ba0dec43aa1cb240e1c36ceee12bdadef8025970e19fabc7c240c42b26089dba1b71f07ad361b27d79434e5364ab6b55ea8e4e49ec1bb2e6432c4149d51a1dc7704309c80d0974a13e067c3c86c125441d3102279eb8ec3718691892e57f1e95ac61580c6acbcd7c154147f1b1f76c75a3f36d544d418417d399a84e7a0e50c625ceb9e378d6626e6d82683e478f3916192c0d149ee58a3aad4d292892f54660718c0fc6eb850c62d502920e8ecb92a60e35310e65a2dd8bab8f6d74d8e5a1ebed73f775de6b1b4c9e7ca4f7e82ccc46c8b37ee0da50c4e6814650847d808d10201487143160b1f338b194e1c90d19a9b1f4a8c5926540fd2309a7f24ad7dceb4a4a7e114a08008cce2d1f32e7f7b8c2b1b4725a067370b50bc010a0315795954177140f46ef22bdddf3751f8c37a1f20963680863
                else
                  0x57b6f52924bc22eebced7edf400c1cce2e8a12fb137259bc338c8e0aec9d0bb40e5593355dea418e42a03b864d77b0f7b2b862bba703ed78af0738db9761ba922b449674ea96095ac822887b76305fa85f7de150c222d208b12358589226c1d41a73734e2db605849c94e7ed34e16882a0da02adc4262e0c7296f556aa50ca99c33e036d7a6da65048121d316441edbb40875f88e21192420509d400ec0b1581ae2134f525790a40d12d84ccbe823b25b469fc8cb524e7d467e4a1de5cdd022a1a905755ba5a2e65247b1bf74f8909556d9f9d1f2a92b13c9347f39448283afd0d64b305d4c00e9d807a59766c0c723a17115f07672fd63009e64bb3e3176d1e7a714a1ab669252b5744b8d018c2dcbb87eebe71db29f07f7b67e5fc8766630cd4c49e850eba78bde813b9c9ec22f74dc83560c55b7eeab0c729a95f720860b387930860037
    else
      if a < 18 then
        if a < 17 then
          if b < 5 then
            if b < 2 then
              if b < 1 then
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0x31cc2b4510071cc6393ac8e7124dc1a4a8312c14e8e6c03356a8062e1efc48849e2233de5f6b8c2346a1ef74e2d87c3829457350d8565a9e4ea18ada72c1c782460106162e76e598b55af00970c5e8d5c447ab425484c380f86e769db96ce13c4ba85cb235eaa4a4792a62a44c44f6352ed488231ebce13c2ca18be339ec31db2f4b3ba51d8ac6d350938d6c55f2b13b984aca83c1a9289f2f126ad53208435f6d193171fa3af6ccb3695f152d8e69ee1421c2b415fc3788b8f953a01e74eeb220192f300978a2d766c9cc3ca6ac9c084c98c5145129c88dcfad7a4d52898397568109d50c28bc8e20b098c4c52d211ad16684b1767adc23740d9bf68c2aaf6b775c09d918159c68411aeb02415a0a9255e2d2320d8159b72621087e86e13b9c9b2070d6924feab8509a831920f3f89cfe1e8c44f04cd06a6bac25943c08dd9018cac3ad625
                    else
                      0x1557368608395c760e24b65cbb3299b1821c05f396c458fc885911d029b29e599fac852979b3052a731aa93e8400c029b24af1da86b964d2904a8699d01d28ead6d458589d23384e66b7278bb72b3d8842c180b2261032a34d0683090466996ad2c7330e02cf03c4995d88e70b6240bc6cf752d73ae0f04738ae903abc666bcbc52422ef9a9d959c8a1db4c41d76b6875551a23819c73595ded63ae48dd88feb758c4ccf2bbb2223c620c410142f0f0c910d60362368c46489a8380f2a449b343c174372aaa49aea970403cec24a32d06c710c04c26249cada82b4298cea2979ba79b561d3a9b87d2822ad44e1876ecb733d6eb48dea97c5a3e921b24107e8395b5f96002bb5ded8b5f69d1b40164c8767032c6d74ada401472280e7352eecd6a5ba31791ade4116b0276e9931f5de01bbd86b4e1942bcf15491355552ee0606a4997dd4caf
                  else
                    if c < 3 then
                      0x9ae29084807a59259f6e29d7e9150e299cac6845ef63392caac127af16209e3c2a9b7e8a14e0c0e5a9d7ccb8d6b66638399d954dbda0a83a06b893cc4c62fc9963491b132d64451157926f32c7cbaa387990d87753538e6d9b1788d8907182f1275c827d5720f001546dcb7b008958a3046b6c83ef028987ae9edf1b4bd1b85c693ddbe8e092a460045ac878f01a9a835671d70a688d7e4b4276ac159a63232e42cb28723a61a02769443392794767ab64d71b1d18db9a2d31116a1bdd2c0dd2162276eed5e1f3118a35fe065ed10d5a6003a4eccddad9f6d501fa9b4854e4d4a214c0207d5785a33c6f5dda98601113b14d0ae64951bc85dc0a0e97ec0bd189965e4117466476e9e7c0bb319535adc4d78229bb3c1d17334d4f69f3976a74d90e85dce098811e5e6814f5c9d0f8b7536f08a10edba34cce75335904c7240d301553c26e0c0
                    else
                      if c < 4 then
                        0x4da97b671c91b2cb330425b59b7362e082610f9814595afc10d05fa76e0971ceb81a40a2a6ce15e09470408ac17494f0bc978d45a02d5dea621a3adc9639b93f8ba796e1499e2c9e97552e16a45100e872e8758ec5f2058b1afb46d5d452b48404da2061e943964328232011daea09d22946a104f311a440a8513a5c07a51b27a32d8f039fc5ecb4966ef1609d56d09a74d4d7a57ab32a567a5212b7c583a00117f715775ca32aae17a2c68467cfef8dc0d0d003dd1aac1e35cd7b226c19978c1340d6f23f226f47ee91ad4941b0dc684750c764dd825e9f8975626ad0386b24d725b7f355d5a1e0095e1ae05f713017495ee0011e0a94965ea09617c3740d6c0e60134cdd433b25dd43c93489a30584bbea53939db6036710299995d976b0650e47efd13411aea7b5672629beef3460939d62ced160db9c565837a2f800ac50b2aed1900d0
                      else
                        0xa2cb67ac1e4101d47819500e2f1082c6febc47a752ea50024d41b80a351d4f08c2cfbc0c217b4be10b1f5cb13a44fb2e4afe7aeb82928984e18d27183f41b56768531f09bb5b979d1aab5ab093eee49bd96ea349a26340d2f82f6d9bd6e90c11c14cba7f29246a3b492c5a911eadea20ac609a7a0346f0ad282e4c5ebf0be23789907d37356f12986663d17438ccf2240649472779abbdb37ceda799572d50860c5dc8ab055d760c5b50f393b3e1b3c03810d6a7df4a7a0ee7369cbde04386f3b68dc55cb3e5d563dc3488ac0bbb36a46c2c9de0d64d564c855669c42b33450c6d772eba7ca9631c062f1ac0bbb0516a0f081e1f12f5e5828bc597367e4b6d11ad650555904632e2af1cf599123c7520f5865beb16b654155c8f51ba6ae418655ab55fd5a918a6e684e633a4f3a57cb710b5dea6127567dbb659b043429545d052dac50bb0f
                else
                  if c < 8 then
                    if c < 6 then
                      0x4baba8e54199621bee8dcd9b99acc7bf75637049f9f1c0949e28291790a12e11b8bbb91f6256dfc839e15083df6ef8ec341d2d1e9b99bf977108ec410020cda62219f254c296d1f4569d9aad9a9dd998a281b4d4b82410ae8f1115f840a05dcc6543248127dba873af58435089c30deeab9675c6f49ad816c08d23bc69cd1a91f8b5b4d301de47314a67a8445563b66c0243bc105e9c2afe0529b5b37190296620faf203f49ef229ee88029c4880513714e875d25ab481333429a7baeb0a8b289b48f0f216c07de9eac2a9c9893d1d365194142436d4af30e57cebbd360fb763023d0461383456595181beda4b1bb588bb66eb637763bf4d2a673a647d664c151da7ce9313567013cfa407ee46293aba9c2d686fdd6b6b216d62d379484de1a4c23122c2bb391dac80a35ac8867940e7346a4082c52e2915d46e79822c263558e9115408c86
                    else
                      if c < 7 then
                        0x12bd11bc6e92dc7aac0c1aab157dceeebf236703221eb7e4aaa637ed51a4ca13cfb811d3d0fc64654ada3222157367b0da481ecda268b741110f0bb238eafc49c5564cc653cabad7ae142134833120d92915a79a64e62aa73c66a9cb15e863bb24d391ade0deafac8a42041dbd1c1c1a6de87624004d51e2d7a143665286183a9c2a0bd96e37b87c365a559623f1026368e352f1db87a2620c911828148235625ebcd4b8cb9871c302997b4e8acf2d7cdd1780e0aaa3501db538c443dd14b7d6c3a6dff3c54f73659323672a7cb505b394411a4072d5d9ee2c9d2445525958bae6a9d48e6db21c515d118b00340dc686bdcbfae338d2ed02a2c8716ae954128a2d24e1b6312317b0c42b037f7d3148daa2cb0cb8c1145976916b62a72282bed2148d0332415610c748056709cf83a742dbd0724e0ae1247c9a8e476f7d7b6c5d4296699cc1e
                      else
                        0xd6ff3c4a3c07a1d1cb14dc4936189439c129bdea09d189bc2447faa2d4355f990d169e1c6b217ab4fa2479ad1aa31e0a5ee856aeecc5593614b975c84e5e492b75b21f5f1e5a2bd4bef43aab182624d87017c6c49f5ba966c4165647137e2939084a12ad54a0dd7c975bcba7a923bce12900edde694d4347cdd1a4d64687a3807656d6ce26fdee8e57ab23782dec9e4ebfab551d5eef8f48aa5a7683a9f99d5228ef7842671b792eaec3c452f6b624f8a7444dc286a72326c8aedecf3b42d2c84a06366382ec7ac57cceb44ae19ac2947c742cc4e60163668f1bc1b503dd2182f63061b49509dc9b40576c6364e9b1909d96e871a04e809214926744615a931f88596398f048092b1a0152a765710fad8b853b28c31e39478a3ac64947b70732d0c395c3856d3e3cba0508486c715659ed368551ba5cec6ce2f008248668d36e092947df6a9
                  else
                    if c < 9 then
                      0x483329cf6e5413091a8e3e05159e49cd7b4a3f0594b6ab9fb99f2d252bd71d368d5e051d2ae0973df3e3a1838a81fb0e2c04282b01e41c11f7230994362a0a5b13a7403db284fa13ddf69171022250735c909ae086cee492915e979e40abc5e9ab28a731824a0b312683b6fc108ed4422c000b7b370008b61057b18540f07c775bf0b7a8a6e6080f7689c87aeb4fc9c357b083e81d784efb217fc295d2ae18604b0f72a8b39d1685136918a383ba479dd1b10b46639ccf60be8965defb9d4577c60ca40d223ae04dcac35498002d704a64a7297e2b5a532ec1b53398ca84769019ed1f3c0f84595290284c011b3b9a13bba7e44ac3b7557394571d95126f176b16890b3a295a7708c1f12f1a36449e769f4900a7e3b875a8a861c8c5a37365423771b0b120a1668b2f70ae0ccb23792ce4c858b57cd2ee6b92bc0463a2d012bb6408dcd3b69
                    else
                      if c < 10 then
                        0x5de126df8819730c135c5bc907819a56a69581aaac516d70d71973ad6ee2cb46a2e05291db257959c994015e97c6b437dc3a829637268b648a883e04dfb9bb0fb4fbf315c5a291e921f25f16be0c367cddbc41125e8278dcf3b604f9b27c45721b781d5e349f180093eaf89578494955bacad1b423ed23dc001a8b8fc740aa8755f2899f1a8e9489acc07a09a3cfcc6ddd084cbd5c52a9fbe69b4b066229097d18dcdc6bac7d4b59ae146da3475bc95786eee5815175629709279419cd480446a9b43b524b0960346464887b8d8de5570071993b8f435a103ca4758a7aa4cd6a473cf4b387455795f7f9bdedd5a5ace2f1c0b3370a552782e59560768649ada199ca131be824b47b895a1594159d7c14c092b686a7407b4e626593ada5a471c93b6bca8ee0715c4dd3585cb27885b37c078810c41ad19d708221b02a41cc98b56f8de9bbb97
                      else
                        0x2cd1141dd99b1a0d677138dde760915ef35a662a139877bce15f140d410ae24df337625bde678a094e0b17add7eadb353243d189d59750fd6887c48f955b5d1b1b5f00b8b99b5ab9c4a20f8dc1ae5c9e89a1b7f4df9512dc685d2b8c1557c4c9665efb267e582cc879a16f19a4bbc0c6cc5db1303576e47b0843c238452a8b7ce620d9c0427a67de5ccf9925facf4d5bc0185c4f1e1c7337d19af5b74dae2d04a1932150b711c885c9646824c40b2de2de8f4288cd870d10e034684159307d7cb2ac566a3bc0aeac14c80d8f30766fe9e6647130f00a738f24eb3224f78d485778acb6552970595d280fa424f633bda2ed1ac68b4cf0aebaf29ce89db147d17b72c7de61d89ae306be47c40787975734f03a76b901ce40753e905ef112dd1ce82702d37a78a0e09d4ca55b01be7506a261b62a20bc36469f8d43a766a8e06ab8e66307cd978
              else
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0xe6c15f004d4a4871d8416162ce936619c8a4508e780289fc713388f3a1cc61689a863e181c70af6c50aef0d7ca0b14c07b13e5d2edcd6072454524dfc95f0ed7319d3986dd781cf1c89abb54a86e24c9ee523efa3a5d30433248753d0eb912a87dc00d78fdb0bfbbfb901269ba3570be8716b1e567527e4f84da171c4852bcf9c79823d23d38fa873b563cd32398c6c3cb07f3e9cebcbb1cae72a0209a33b106f349f3ce3c01306309fef52730e1369c00717e4c2407ba901efac6fbd98caf053ef8e3db021315d41339c569072927e083a1889193ef25c84d600762e3629a6e8a1db2a548a55c5d4e49c63bd5885c61cb9e9b4a162fba5df4601b9c14f5f8de89b7431a266ee13a7c54d4305b8f6b294bbdaab03391aa0b82dec0982a96c14de680272e7ecbd9fa9c36bbae83684c459638873a5c2d5cdd06f4422a24c2eb1952792a2439b
                    else
                      0xc2a09e9c0bd6568dea584f1777536c07026fdf80303110c300f9a47dc2d087001dd63e9cd5be65053844abb93cc704e6ad4bd93b10a018c8e304b5833dc2fc599d5115fdf864a608997691303c5798b20610d746c5648fa93810b6c57c21cda1b8822e4e711ca2209d5d353a0c8cd6b4bee3ba55dce03c1e053ecb55ee793b48b8d28646bc9430c68e468d2614b9a644d2bc668d461f906806f1bd0f2f5cd260c2079b5f325312b82df088a16afa3f0d4f1268765139c48432c771b16a1378e7079d5989d5bae752f808a258e606ba1224d1db8476bde2861ea432df573c105f2d6cfbd637075ba7b522ac67d0ce830a20990685672005a9a54b0c636f9692e4b4f670a310e5542479aa01c967aa7335cddb43593b6637a84aba97bc215cf4ba0c1a14ec91844091f03f242ac60dc2138e54217bf9ec9ae51b105bcc47b70b91692b18c2534
                  else
                    if c < 3 then
                      0x289d740a357b15ce59e7245c33c110e6799dc6dedfc503355877f23f07f362221d1759545a6988cc72873245e02e9c105835a98c74d93793ebe15cf03219d3471314b281082dcb19578ab49602cdb49f26d932974254129c952c1f18b94446bc648b91f17dec63cbca3140f093980ba0db622b976743934e1d7e17399334aba015ea807a00b9357a08ca5a453c1b120b3b952f3e7aadef0934acc9f64f1f03d6ba5119f288ded8e3113252803ed6e79662f0a6d151e7cf79c1a0a65058e96024b140ae708335350067a3404ca4a6c3c65533572af028a8f54db123098c46c4ef31be290e4f21eac6178891d0348886654d0bdf9ddaf2976ce02c9d331a2375eee244ed9ef84948da6186a241986184fb053087a63094fa222266997aeb4ba575bf2473ac73921d37fc8a9ddde7b8306d9858d597c054cc0562a24e343b2a8af949798b89a37
                    else
                      if c < 4 then
                        0x675ccf6ba26e8472302945ed28f44241554fb2018c944af9e42c7745e3cee5c3a1e6aa8d73bed21fa6cc23ce1f5e86f5a76e908d680bed1c98d0a2abb1f5ad912c4a6e4b9423b1cc985e33e977e9c16364427973a2e47300dd42708c143a52ae3848e0a5560a2b48684653b996177a96d322d5469d27ae84b1080e573699badc1125fc0144e9188382dc35c6346610d032f7f47224dbce0e090b9baca1e0f8df58260ecef620baf9d2f81bbd385eb448510e3e047287cade3c47e6087114cbb0b6289310da2321ba26c35b1e49beb23e9af26972ba50abcfcdf4f6b8e6d0e475a00252518cb770cc1bdb48f3c00d1c707cb6c6170918b0274b875e76f3bd9ca754cf01f94060f9e56db1a53c6e0c6ad66044b72b100ced6fb0716f8098dcf5639f36a326383c890229c08979626492207470a2f7b5624247da76915d57b5d44c9712e073c07
                      else
                        0xac90753e768090364eb45e8770bae86f622eea9b95e1b9d574b3eb5981b680c7eff02b71dc4b248b21ce68b2c7adf198936dcc3abbe8a0c9c069e7256c7208347a05703984a2f2dbe45a0d1d70e86176da0da5c11627f69df9e82e4f26829df05ea4d0c41a815e79119d395ebf4859d27700ef74261748664c79b520d1c4b6700228acd7057ac60faccabb5b91297ae061264c4537f410e41002fbc0288b662404f03dc1b686a842b9d7a957b8cf7851d90abae25cb45f4551f0b4e65798026231857427a7986365922982f8def01ead55706e7ac9d599a62d2dcc5498a57ee66c9d34b4e60d7266a8a9395dafb41acb46d716f25c2d371a8b1de974d2e5e3d62ac219a1f4df7d63947e107297c211891da9b043d620238a1c5574910fe1b792d61d0a8e7825aad5ebcc3af948e8d75f2902575e3140509ec63ddc1a8dee355843503b55c14
                else
                  if c < 7 then
                    if c < 6 then
                      0xa5e3592c4b919c42606859d78e852e9466f23a4d7125e67aa50a5328fed28382798a346ce97dec76b1ef22a996e6b60bc423a8c6e43c3043f7d848a4b783979417437d6b37ed39b636f2d7449c09e5e7737d6929185bd87ee5a797bca7aaa69fe695269939a95134865d11308036a15901d4ef95dd606bcb62c0e0b7c86ad6913a51a30da452b3b73eaa9a4dda7b3d1c419d61095796dec7995841b859275c85de0f892b8ca973f66e34d8815a9ac44aeab68c371a59b840ec06677ecbee3888923210b5877287a89aef854208f1ce7e467802a142490304b0c075770bf1314a02120881451c5527990e2a27009646de65e28310e48b9d55b54426a0dcc614706ef0862ada1909cf4e24079c2c8692daf8845d6192fdfa653c663971e31d271f5c3ca966f3d9f2b81b5b5bd23407a22340236167792e45de59891d8da4771a339e4d313813a
                    else
                      0x4bcf01afc07a41ac2dcc9c0d44b5b9bf0bdd1b8cbb6717d7df0a242c10cadb6ccb4438c1c841fc96eec7c91cd9c57d5036eb76592c32d06a9a5e40ab542012318b0c585b735e25f2736c7b6af266c98bf822dc5bcd8686bf9adc5467eb171d223a09914e155c701d28048d1e6618a71d5400783e6a539378ed350d958e235f8d5df0d488ae90c600498abf503cbdc6403ea62fa3a51f9e5d84271b9f5de491a5e6f16dc14f814e84bcee06771099e5c3ce78c18eccd3346bc039e9ecb2c897780eaaec489d85d0f7d7600d80804050754b8de26adc913c5224850675e20ad40a5593ccd8c749a73da9bb5bb1a0e9ce79d4b60d80ab1124e83418de77ed6addc6a1e79ec4dedeba2eeec9a9264e76caaee108a8a2803dd834a8967fc1098b9232251a8f2def197c33935a72809f24d4ceca968618c0612ce16aeb789a1499aa384947c415d8a
                  else
                    if c < 8 then
                      0xbe34220ac34fa158d92a5814f22e65c556c98529ee4eb7d67354775205ba94e45b03ac1d1546da55b2f6c46b24a7322fa68bb9cc7ee7c1074faa441409c7b05adcf8ce9123565c20707caec80c1b94a25c16b96624d7496f6a698e2cf52d6a723630a74a6919cad9a938b426b89e77a3b1761e358411f80f5c60f1c9d2e9b1a163365f131ef3c2976bf8da70ba0e186e2b36197e97008c1541533097eb2de750907c1044c9f160dbce83a031d0232d424aa9b6d41c7c63e2409ca3ba02d64d8283849a45dbd564042199995bc51f220b979cae82b31f05f0672409bd9b741eaae93ec6a9270ccccf7cce4626a5911c4baeab5715b9d31b62eb284cc32a379c1a7eec063438e73ba46e64e76d9cc6e308e17d7e859c4498105ed20e89d2afad5b7d925362ca8107b7deef137580c69d8fa27597c242d88b9d45fd469cbd98130be88cb2c506f
                    else
                      if c < 9 then
                        0xe82564a8e5b8109c0cc39e0021589f73bead16a965d08128609e63f025e189775d501c6736cf05b2f384c8aa4add4acb9f0900ec3e4496fd40e4c779c49b87df0b03a6764770694b081104eb5e1ecdd2867ab7969e11d31061d2ca2cd8969c3cda5456e5c3426e77a7f15947b235d717bb88c3708134a97a2b389f00ec0612761531729a3aa4dc7e99253bb6d9c1922bdf0290c6c1cb500d13a56654499848c8cba34f03aef0b9320c6692ea268e14c52361721ef2c96e21dcd12dc7d6101efce522a5c58ccb6298e311ac95a834bb546e3984a85b2ae99ef390f4c40ab4bca0cf49dc5916c5eedc3410728a971df31dbd98bae52e47c17b67695a9fae442688132f4f21d3e0e0b574f38774090bb74b297dee6907479a9041151aff310c84a2b4d38e3856a73bb3866cee0d30e7c91887091a7574c62a963a00765e7a1897c7b537092c417
                      else
                        0x914bd42de80f14decbe8a79628620d816d0c206f12eddb756431f0172c782568ee5011e1b574719dae74b135956144ebb1e2d4d377a0565e6e3ad8f976240f726a36c637d1603634d09cf97b6305b62ca25a66f5b85bd2c6804475b8fa9b982c2cd82e3a4d2cc8321bada2969e6917ec6a877207952f112f2621688e72582433bb6101aa6790820802280598c4520a49d1774bd55a2805e9518591989071302078e9617e69d2c4d9c2edb45655828f3704e2d6dfd4a07a49771989b24f3481ee1f2b159391703d0c098ab61615a2419cd0dfb164e8855177a0231c6949d8009072a714a73590df6f3b7a7e8758caf3508c542ab8b91a4d769e8c9ee6bbb9f88d36dbc9201e6c138ab8d83c34042008f21d5b3900b0e091a58d6c782177aa0c0abbc674f18212c5b5e855d5e246ca81d98029c54b3096fdf728b8f864c68576686c807d49ad2
            else
              if b < 3 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x96063b46bfa9a93541c2e5c851d50a8450a1d860940502926f6a28c73e264b4cfd10e31093a6bc7bcac3b1e1cca0a100f59d296fbe1e15e8e232631d16bb047482b0c23cd5afee84a366eebce4f9971f41c9c14c8ed83147448cfa17bd17d6cb17083eec5c12a1b5f4826e5b4a38681d75dd6829146e42b8e6e45a751cf57393259ebac0afbcf8744cf2a56dd8eb3ce043ba39685221f28b98aa3096333b6216445b96cf62c0329d189de219920607245d720681a41d33cf2c45784dadd20e6a60af42d2e0f0fb1c795b31da4f9424ec828ad8847658a4adca7d7d5a7806e75d07e96d6065f1659d10e8b1a8fef66a59ce060f26c857d0224436858e6d2ee25e802371da16046d71168cf284ca930996f126f21cce95e1f8a32596512b84dd4bc0801dbc5c2d0cbc29d16adc004299c441967760941f98d8971dc76c4fa4b6550c58a15e59
                    else
                      0xe6f486c260b18fb82882f5493aec1ede3cb2395d6449460cae7a28eb011e6681f8a8ac76c2f05565ccf306bb6d29d74344c1b39422808daa621f54526aa04e1197d4c3a535b51ca35ceb542ed3b57d756e96d32250cb583f1ec954c322e87365db5d85aede77e8354c039a2382737c898cf30f05fb6509a20101e6bd0d179f593c12d8c0ae16d910536a95f3cbecf4e1b323286360cbcfad4ea0a6f115938c78fed0b6e45f09a7fba065d413666ade089f09a52081fb62355499649ef7a5c2ab1fb665453d71e655dfab7872123d41d06146ae349e7c073cce645600487ac94a9700574baa31e25f40d5cb1cd9e1238ca4e8fc3ea246143916df6ba31dc1418bb81b5e32093c37cc861d9399b04048698d4edceddc015695d199e66bb3c1c91fb57da328ad175aba57cc7ba19740d321af019e296c9523743f0553b5ce7c9a23f79030148ec
                  else
                    if c < 3 then
                      0xdb1a647311a22a568f3e4eb634e0eca0844fb2f7d61aa421390b58471830e543a00a02cc269cec82e463b8c75d8d7097d32e855c31fba84764461ba18820ac34180a437617740c7528a9a10d937beae6007e8679ce8ba2bce81b195c95dcdad1ddad48407a35b35751f0649f51513645780bd9a8c676a7ee997e4a6235306a101fe8a887bb759dbe86ef5efe71a8c23945ef2801ce61a70916e573f21ab2626b98800cac159fa001af896b19aa924a85f50ebe9c4f61c0ea60b7ac7336b3ca9f93a0781dba396c7e0960e6c32a3bdb0bb6f139e426e84e0f06deba8a2ba44e92319c93c3f37ab662da9a558bb2a8442d589dfa434a3c521b2dcda410e94d2b52924f065041338503676355b2faed563485c52d9faac493ed90064c3c189ec35bb346fa34212e6f7084a4f3b18e89a05a6d38e1721c9927750f73ceb899104168276f5e18451
                    else
                      0xcddd9f9e0bcd27914d64ea52966b7a5511bcd63cc2d5eb49a8bab2434dbcd33356d163c8a2ccfab495f8edfdb77ed48b481ed0480ace44876fe1b1e12c92f3ddf89d85bb0aab71c9d369fb09733b1f79578cd5725c8db71d4100547996ed9e8a2c03e29780b9f12641726bd84af0790760467444918365e2ca014970d75ec642da8f6636d5032ba7c52047baa577257bc6935d90fa489a95ddf3a2466f15426ec625c7aec912ab2d4802130b5b957e1bbcdad1e6d4a4456e6443265062baf861e22505d514a43c066e4e198f89e0e3794529089da15b6d5288f0735634efae3676487999ec3cf9e7baea2e0986186a9d01d19a3415b6cc8a0e95108781292bf36576032be3a44697573d0cd95d5788b35b2427035baaae708b5d436cd1c2f65e94a14dceed1798b3149aee990b3c6f6fa5f4ca5a5c8688aad9d083ea537c78bd1661f630b0b
                else
                  if c < 6 then
                    if c < 5 then
                      0x2b0521e1460953757baf8967437b8b5a9ac96f6c181cd990f2e70014798423c4cc80f09c51b7c0e3bc0219dab2b29c6b1dff2f5509fb26a05db18b1982c8e581bad9e1aca9b7986ae6f6ebd41b070c00dd5fb3f9a050fac288297285064ec9416cb298a8f548bf7716cc1d9febcd1f105897b2d058c9eae003c1041d7e18e2089d830e6a6a34115d8cd030fb3322a3ab905477862e6b3f31fb79f7ca542b880e00a4b29db11f776707579df260d98ede54059603d18205719f1c6dc86706c395337237c467cc9ec7e948375b3eee5f7f5d3244c0e41cc00f49eea7c741d1a9919d7a5e7802ccd9da37e0d297642a1362687a75d25dbb9f37934a1091bc44f97136b9b8a740adea2dc04eb536388e07756ab0ab43ddbe616b79776535cd8348b8bb1d174c335c69378221a8378c1438ca9bd35ee4d8dab725cb3acb61fd88b23e5d22a1d22f5
                    else
                      0x726912baded3aaa0a31787434b54ceedb9a3062e04448575667b7781c5f5da395931483a7dc604d6bc53ec8d350f2d66cf63e1d3b9eb52b82cde42f142965a7a5e99ab6a00924a792bb10ca9b67770143850b0e6e0c2c2b1e932eca600bcfc33497078e0d7e2a0be1436fd411f4ea7336598b20d506d65c94aebf22b9142a42e5edaf62847ce92e0d014ded94b624a12d571bc0b8a0535b1ebc6b68c471a74273d4567bdcbe7ce9f8393c64b25876c9ad39965d9d667d86479e8a6c62178df1ab3109149169486733945427b1ace0ec72ba331baa3ed75cc8fca9bd02ebae10d687ad01d9f1d52d4971219748a60fdf715f6a01598dc12a992b31e89590104644ccb6031f6e964de12ba47a66b1645763a7193802cfac0af3095741e469f9589c9380f7c162774398b6cf11ff2911a9a3e9e9883f52d5b77547b4abc7db26d00464d145a79f
                  else
                    if c < 7 then
                      0x202041466dc3eaca6859918d89eb634946b5751824716e7984ae8944bd52773a07db142cecc4fb849850d8479dccccc4c015a3612cab42f234b9315c47ba3b2bc5753d213ca8e928b7092339739bd7b42c7365aea4872b36b3ed7e95974a4749a40b0f8f52c4ccc622c9cb2b2a9add2fb078510789bf51d8cda582eec10d6c199310a8c98ea74c72748599c35231e7ba0932c936295baaad9bca3bcda3bda69fa8c00c4ed7c4c710c6d5d17712121b41414b31db6510e771e0c469368000cc25295779f111b950645fcb1b89e90196c2bdb6ba1705460855e3771e320ce93aa10fe06ecdc59c81d614aecac3ce1abc2bdb34329b47f98118f6b4f565a7135ccd0921915ab3efb4716d2c676d7042c33bf9a0686d06ae57dc0f1d778775101be78c17e0193b5c6ca655cbb3352c124e0bb913b83ea927c8d68d68c1c820a74926758abc78ccc
                    else
                      if c < 8 then
                        0xa359cf7d6f0de06ded7ce58fed5305d8e025451922e9a98a4d1105872b03195a277a8e7b5830305b2719d08c7a56b445925eda383b5a00d82b1d70d8884d5ce804124ed1d0e4f36fe27ce4787e0431de295b3c882460321f2e35acf567a9b5d7b3a8b90af68c9cd5e68b00cb51581b585002299b3bc446b7e67a59e8190318819fee0b92d659e7289b8f4292910955aa369a00b42c1582fa1af2de038cc5169f1d347d6ce5ca07db9bbe6b95291b34fa5a65c388657bcadce52414a6a0319236ce73b63aaa81caaa372279d989d04347b4a4c1ae301f6249528e9909101bc8457908faece58b3135f50fcd47df2131e29e449d9da9a6446e291e86dc92e82279271b7eb9b8f1a11de17736cf37721e70de5bc272eb5caf512c6a3c83969e123a13cdd89cf70c073b36ae98a18362625b2579b85d5799f273b02e418cb750560874ab2eda374
                      else
                        0xcb7d360ceee20067147845f686bcb437085634bb7783ca6bdf18ca84251b15fcfb6dc322bf8f1f44b5330d66d19b3168e8754142fd30f166e0520627ceac9cc75863a5cd2689a2a586bc220f10514f748fd12d2056f7a408051e5fa0b506f3b283ca072cc1d71b1d89bedcd3e3119429c4f9a666da34482b0a43e9e08546d1a3d74245048fadb7022770375eab32d563533cde40791dcf09aa1612a03e802c6997ec3a1acab780492de323dcff002a509c5a6ac33d500f8993186a668be3346a81720791d37b0db56937c6efe3139c2dfdbc16dc40b047f5bc868490813b2161acb563abdc3177e03489c5a29fb479697e508265822932f0c84adb04959b395d5d3c31adfa059647385af0d8e11492115d582dad82cf2ca1100735171f6a8949c74676c7c350a2ce8fb0ce8db76359a44c1f391bf1167b6f05e90a19e4b1984bcb553255129
              else
                if b < 4 then
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0x18fa14a04c8a2b061302c31a5891789319f5cf1b67a895ca51a51a3f48cf4b74d1b53f0940b44585341000ee31240cc44843b32f889f055885d901b5b14099cd735ccafb3ab3357cc7ae08b9e2978c40cf7f090c671195e0997cb4f6c49d13dae668408393edbf8f13bbac0bd3ca8d50ab9553023897bbd7983cb4bf2b8bf046b4508adf946703ae99c83a977a0b5597d1dc065606524cde750d556034b999ddc3951a2340738849999b66523106d022fa2e0cd9063cf523c583d83a653053aa689461ae5a6717974f98408695f016d4b4366908c18e0f1792c7c5a8912fe9071c272354e969cfc2d335681783715a500b2a4a0eba802a38e35861b1a4ce08149187a0a6b6aa4474b05a512c65f05806f83d14e8909a025d412775d1ce1b13f4446ca276343adc3af9d6b34fcdc3f25f10565e58fcef54b5e0a05595e2501f9d0d0c53e62dc
                      else
                        0x5322f18087807ba434d79e52d2e624de77c0144c92783c5525ad8bb8e464a8f02bc13f32eca9f32d36171ec420f0a133e69b27d2dcebc4cd76340e75045d997919d926ceb1ed7182b9a3396e6ca590df02d196569f44450d15c696dbf7c3cef346d08743ce3557794eb8f4903c5e9deed6bb6e082aed48f32f1e756badfbd0251e15a63c20d01e76428a4091d8b70cfaa5f582dccd9d3cef017e8282f399ea9a0258576071f04ac7bd7b4611845f8f9ad5dfc485b443c1317dd32e930ecd762f9fadd18833800d37dc0981c0ce5137b88eddb482953b0762e4c5413d67462712b5615047bddbd8e6375cc0bbc2a5304cd7cd568469db155a0e4e4747167801d3ce4f4d698fc5a525c3819392f13780dda42ea774cb07301b2750b348d649a34f9682e4aa5cac5948101cb22295852202d24830e04c58587aef1151e367f871f8796f7d0b55f
                    else
                      if c < 3 then
                        0xe40888ca28fb0c48548a69e0cc9b2de40ee8aae4a218e56544648b30f48abebe8fb602a8c2ab515f488002f5dc7520e87da1cc88f647be3a6bd5250d6a7f346c6508eae177667dd37a374ed41c289a59c6ef3629bcbe85de651bda935a548b8c12ecc679116c7cc99e6c48280b3a1e49729e2871f16e10b3698a52bf87332a88787a311ca2dea9cba69642cef117b37cd36eada7c69834e551b5f1286572aa519a50434376d37ed108c3f7dfc35b590773d5bbebbace65793568479e1910f085e4dd9445a9db2930db3ed5ebc124416a1f38ab1222b138980b8cc07168bbd91d3ad5c5deb4e9258c54af61c0c9d388a52b3f0b4a22928c44b9a7c00ee23f21644c0918e5e1389ba0cb6c32ed3cc820cf234667f832e9a90fbc6a1013a03cb3d7d8a9ab103c2ef1b8b62de0f0647237f30c91d909deefc5bc5d228d233189acb63a8b80ebb58
                      else
                        0x623c7c680b941dd39d3b6c782e25179ea981102bd687a04a62d1628a1cdc5e12c4a9a5b338ef3785aa1298eb6949b48c130c11c5d947b803391841da9f41e8060edaade14a78b2c8e3b5a1e1cc2cb5c12b7e0b16da2717c67351523694e80786757701bf588614122d06d6a8e70615e935a648313b9eb64579702e3579dcbdfea8481a3660d2818b253407b555e4a2929eb67803ab0886c4b3cc1212d565ead7570c2e211e4317ce3a87eb65260c15a79d3f41f04a53e5d8a58812f0ce54bd6a0d899c351dc50f8ecb668045e8d6e532f6cc9e79fbbda2d1b1587658864b12dbf3994aaec55c93a1915358348c1ebed9e8f656938d9a1fc11ad24cdb002074454f297476601b63648ac3ed6ee974ad701c3c2a5bc2544ce0420809be2c05a489b17a0e35f20f29dd5560e9e658fc20ee4b4a9c99a799221ed0f3e9a83d3385355b80290dad8
                  else
                    if c < 6 then
                      if c < 5 then
                        0xcc482f56690ca2ba06d843353eb0b565f1a5bdfa40a0557b29c871b6082ede3cda33c7e9c7b005eda2863209e5862c4b3b11acdab3cdcb65dc54faf99b457a5f39534f48c67946d40e3f3b2a351f5fb0094781b26f3bd2375ed52cf1a35dea0a8f6d135954ce167a2ea01518e50a55015a333a13d74e29050682e920e5dc9d58d1d8bb73e4e6b22cb66f4f16cbaf21e75c4a7493b6fbc76bb5a5c66b2df391c159518613c63df7d45590431c18bcbe3a1ec52d8592e9222469b69ab697d3545936f6b1f0e720c3699e10f0083c7311ecf43a3aaa92d620e805ab6204db975faa9ed1422c8c301a09363c21e84ceb9ad7b097ca501e431d4c2431d88d4e32f6f11d8b804a69aa57e3aefc119b93d5326558ab1554025b9d680b0c7f67debb1a55c4601657205c0f5a0b5cda849a85a5a7b5c0b4be659df580d87e25d5aeeb371de97844af0c1
                      else
                        0x6672dd1dec5d770570728be7e55cd910bd35346df1d84110c4aa258e651c4599cf772588e2d5fb69d91c81ba7793499a6c1bde338a4c40d2314d862c91f3fc04d01117be080ab9cf7c13a0be7c863c21f438a19654e3b2b154899ef5965caa430d40637576c47492cb2e407c97b831b33253eb173777634e81c37905198611a59a1677f5a2824ad822405982c48a7d9adccd311c1954885c01935588c56e8edcc9294e46db94d556cec8e94895b775130cde951831f4e57972d22c5bb2c5105cc24233bc241956292534f5587f8dd8a4790ea87e7ba05ee8e21aaa17270a9c9a0e350e6f6d026739ac530e1a445a104645c5d755ac74738c9adb56edc66b87bb72d9eae5645decdad72299707c3912622dea1427641a7814341ea8dc3ad6825588bdc7274afabb6b62eecd8a81372e719680b62bd25269ec1754c02f220193ba1cba74f0d47
                    else
                      if c < 7 then
                        0x6833d56b79ae4a399ea27a877d76c66296b34f56eb2b0805bfc1b54d298cd0615c3fa4f61d1f3c2ac4db69e891788ea4f2338b776c502c09e534556b6c220eed478f6319d9558de03dbac81b72875ca6b736eac64cae705f4aac64d150699a9682f0c6d4fbddf2aab28c1093483b213a130031f43b284512b2124b815a8fd61e5431d12412b3960f65cc5a0810b227f7a90820d869436cf61960d62f0ba505a382cadc018a562cd4bdf64c25da838d5a248225d18a9a5812656869d30a8ca51fb208178afe9b78a851b615953296dc99370a96b6dfe3cb1d26c254e473e14350c678f68ef1aa82624be7554ce595a8dbc618d43ca034b16d11afbc7ae53d0cd5d4c517b671b077ca57b9a1034303ce64d6bd2b136f492a0b14b175d33a60a99f91b426d6a8f28d59383af1a4eba3b560add5a75b7a31da4c33ad3c74c399719d40d2a41d892
                      else
                        0x460d02b1078107b3e239b642036890f1f471d6080ff1e05376e9d5cc43269e688f0817b475f6c06c9840af92a412c47b3c8369eaf86620f00f1cf5578390dbd674b3489c65e80981144ba5258bc72d06863223a874d7121860e11cd2362f7e2d7fa510ba7a04ac70497578ef1237770f0d6775c7e336a04236bd06da536e4b8ade03cc287e7c4e4d10e06167a50415e2704342e861f2bab32200ce0032ee63958f1f693a267804374c2a624cf482c6c5f05445bace075866a71213620a7cbedaa08dd347b15a2721e6d1cae9d67a9bedea0cee3b159187376b790ea554eb5eaaa052534280871a7b91cb37aa86bdc325774c5d2e438e11e581104c46a2d40836169f1a229f2a09f0ecb1c680563684172032487642cd6f35a8d264a46784b3ef5400ddd4dbaca5bea53187994a0e89cba8d3d65d262161db16fea71a30ccc0f648618000160
                else
                  if c < 3 then
                    if c < 1 then
                      0xf0b7c7c72e672272893cb39aa82334c61a2cd3c265799a4770a870539433d634ae328877487221b88760735299e1ccbae2e7cc15095f86f8400297c6abbe22a1fbbac57df72bcc372b62e0363b0fd79a413620935ea766cb7bf8b9fb6784abe5e40bb141c03a39aac9b08076f2767bcda4267383667441e97213037df000b97e2ac824a6c55f303d372e280152aa44e4308dbb6413dd6ce55b44ca1bf397701584b7c91b4d4b2666e653b9214de09c6e583858cd1dc7d659a641a67d793ab111969ea13094d96898e7881ccd6b76e3c86e583ddd95a6001c905b169c8d9ea6a5f07d40c8c67bcd630b181abc597b9b4d79d78c00d4a639aa8d22444286dde4a9a1d44b91e31b5e9745241694688b98a8324ec56d270b8677c68d216d971cb4cf0d09c95444f04c0506f0c68c5593d03a18ee4aa48627cc2264df203f1642419010ee90919f4
                    else
                      if c < 2 then
                        0xa460334edbaa860677307801eeb3d6a8f946638e993a63c787baa101a1415690e480e96d6c965a7a648c23cb31e733895958413d2f12086d719ad9110bbcdac2fccfe58e51b8ec53cc03920d60dcc280b39836f075d77137a2130dde8e35d09bdb1405cd06b042fb8238ac273a0b63583320cd1920282867ea3dca09feb91550a4a32978320b8212d0c1f224f3b6f1295213f60e4df8e6ae616422b090cba97f12a1a33797f3ac14cafc334c884bf198de2824d6da6a82f037f236fef6ec5981263b500ac870e0fb9f52309392506ab5a6d0d0911a6c77932e7506d2deda3ec38ba0e10b7cd068d4edf735c06c194ee2c2f007626676de11c1dbbcf5890d0388fea986ac5e54392dbed0989c7b91461779291b704e3109eeb0608220de8db28978dd8c56ac173ad257af2b0b8e8d0a1345f34db36f347f0c58e1678d68ad69d889dc0b92b3a
                      else
                        0x3dbcf6e052a708d51988e5209c1436d2865b20c409b90f3212e947dda203b0752cebae8415eb80b47aaa2b8871dccec06f8e2e59abbceacd2c2e864301d0b2f0a208a6900685e4eb12c06405fe8d7e8452166468abc0442779c097a23986799f1b1292137ad96b6a29cb50ebc726f543128991730eddc4192ad7345104a49c12e87b4c990e67b91d3670283f31b79b2722810ec00e716acb45e6802184f2a43593b7892e89b2e437325b665dd572e376f91b797a0bc91617054762e10f5e1b4744e7dd7cf14f0ad292b577897d50a096db12dcd89e7aa2701a926fa86cc20d6103cc0ad948ea33660b401b198d4e019ddca2970ee301691b6b491ab77373186e33ac2d3061d6d4306a8c92008472b6f9e7cc018394eb01cb10a22652f8a57e99c10768964ad4ab84ea9ca27bbd84d214e60481cb79d86dca541212d94b114595ebca05771b1
                  else
                    if c < 5 then
                      if c < 4 then
                        0x80e8876a200c523904032983e151fbf0a4f0462daaeeb9f3bccae0448005ba266d329e38242290cf26cce918bc1a63c901eac08953dabf53e096d978ab59f870bb6954e1a4ca620de98595dcbd43692bb1ce2ce75b66144e73f721da576400e804d38d72b24f3583663e1ba83b0a8c8815cb8dc41469defb76d771891a81e69935bc7802db2907a1dab9d279601cc5b717901cb6ede6d507e8230b1ae05721c0061476a8f0ebac34bc97b1b1d66c0e487015ce945e343a52199a32db2a98c9686d004b25a5fce15d17d6f59c5e9a359dc0717f421b240c4d2e98585cf9e996261c87a953a2e065f0e2e0945e2f845934854912357e7346a669748a090589a3f05c1e9b28533afcc8d55c1712d1831943f61366f450e3690dd9a81d9855b7c586d2629150c09e2a11377943498d029130378aa1955d787cf97ae41849fcdee634805697d88e0
                      else
                        0xb36c3c68e0dbae7838a9535aba1010c7c1a6a44b0c165779bc7034513f0c517044565a57306a135d62c6fcd97adfb4b63a17a7690e361ed991e7ceabad812366d7cb122cddbc1189b45a159ba981cfceb5c0cc45d229e39bab4245b5d88ed4b7435946839a6a3405f0e0dd53a32017f3c1938a76d4ec9dc7b629e40b0e40d25828758a3c72b2f50e7fa3a1ac1c1de91deef2cedbcc57caef60a0391b26bc1d1b9d43814f1491bc1e552ce8a580879eb979aa2738aa9e934a438df0d31a9018114389fc1e54d1679c5b0ab8e210971242038bacec2a68eec5cb6dc74f9a6a64629745e55ccca4bd424cd0b23255d9035aa4bc345a81ecc3785991696e1b712957605be43d796d7d89190df920342e23dbab83216945724e8690ed961e93ac8cd102a73822218548a9be61d154c74d208486cdeef1272aef338d371781984402a89a8df3233a
                    else
                      if c < 6 then
                        0x273edd5a12c082d32b510a3979d559e65a48ac2cf37dd216897e3c50ed039e38d4ec7771ba67863c5c54c4d8abded1c52c181f41d2d51cd8ea49cd616f25b41814c1779bf12ca74b46f114dcd0cb5367b67df1023fbcb5bf6946bf78f698d61ea975315fae0cf2058434ad47b084a041c7f5ea39fbb8fa53cb34b9d9c77cadec773dda5e85ad3a0bbe6cf2ce18e9c718db07b28181734e310e64be476760eaa140ad908e12cceeac6360b791990a8b6660a61c130fc26b90a9cd40d65e5add134d427c5e09e7c26687d66bec245b2cef55b11108297684a7ee5eaa779ea130fceae739e7aeb475b31b4799082a4c341853816a984ce666773b2c9da60670acb7646a8b074f9f65103254cccf602eae70805e9a5b4e90b8173618e719a4a458546b28630b35e1e2f28c8f52c9c2f466cad897421072c1daa2d50710e6b4a2832747e6fcc5ed4
                      else
                        0xbeab8d5379446c965174de04344458233248e730af4f082ca771a08412b1d10ee3a4427bcf2815c0b42cc892a990c29bd2f02be2d8cb4f75da86ce079a670b25e81a8ebee525fe729c5b78e19def0348eaa0835f1263206de2589553fbd68b68deb126ed540bcb7af0c15f062d37fbd63a4f8baeac4844bc28491ecaa5880d736681c419570ef82f84f7f1bb5c04294a184dc1afc8d050f79ec33392ef2b281764f16d02417d74e282421ab4b6ae3684300e699d9854de750e21011aeb1da1aacefc63c03790330cf935ccba5db474a859ad3322de171e42ecb3b90e728c3324df83305b7645093d8d5fc24e5e7c4e808d9120434d417b53e605ae070783057a3113e99d737d027740e9962024d98c646decd2cd8a28918c39e6ca626ee8a6a7a0bd4668b3e34e67e56ba31916c0e0b5160552f363ca50e3c371d18015797b3793df057b7f7
          else
            if b < 8 then
              if b < 6 then
                if c < 3 then
                  if c < 1 then
                    0x226d14d1cb9453a426eb6d544e5d96b89e3c7224e83485bbc3cac32c2499e7954fa610a7827039aacae9e8e78b600861d4139d55665347c72881be3c917b68066b5f7cc9400f878c8a3aa7ba6bd1eb98a71d78318ba76cb051c05ad55e08c49e8a04f24b874192d5de4e0912bc0a904f439e1250d09d256c661304a1533875fdd7f0d0143748b9314401448629e198a5b199d56f1e9d696d5f11892e14c95861861410cc38cdb544a64296b01b85d22357e40a15ef8a502e1ebb40a1f69eb62a880be17f66b4059a6183942abf65fbab5c843e030f620ad1e49e943f543b31f55b1778e8d5f4f9b1c349c61796d33b04094179d8ecc5954020b760ed5f18d669b7c2564490d528ee35df2ad189e114d8175c10467880641d8c6c7dfb49476b6b404057894581ea6ee6f3597475daae6e7b9001832ddf846a60e7d1cade2f9441b9ea19c0128
                  else
                    if c < 2 then
                      0x4d60dbab52e5b9cb5b94c4f31f5b5b4cbb65839a19aea4898624cfded96f6560f8280e42036a16c325b85a472086187adac5b59637b549567b18028484c1f2e2b01a415bb9cda69f15470e075856b358b61ecc9a274371bc08f335dce1357beb170ddf26c6d7104ef4821785c78e1d5ac940671b45161076771948d2665b5644157949e3843ee8945775cc64f0022a8c0e14d55e373381fac9d800d9418eb338deb78d48361dd4b671e34a56db9b1bbad0e29b9abf28702d01cf142aa2bd614344ae72c1c9622d08afeb0be22c5719cce4cc535b58493a4e9354df394d0b1344435d9872b8d71a69e952c4d0d46d9d333f4185265e5439d15380a8e30cd332a13077319c2b9af180e52540b4736ff2152b616a8d32d032e256b515a76bec65d650e7e8a884c9ad6b0625db16d2b785aee6fc5e3a1b8ac0770d5d9b3314b48019a2adeb24344
                    else
                      0xd2d6ef1f159b03c2989049e86786223c62edd73da3018a8623c46bb86c2301cc9402b570b370fbee2d81519b6de3984c2019dd990bfc2b4237545bd0380eb334d8163977c799f142e300afce3a16e7290c7b559de79ce7387513f1ae1feacf203784acec1b363d82058433ba365a491c95e411687a410e83e8ce389993ae81992c5d0026c020e555be70b3a97891c5746724d9952ea5924b32d4051bee825e430128d236662d595dacc3083758cfa554db40aa0fe94c9b0850b29613bcb07404adee9ff0bce078f2148820db35ce003655ed6946a9c79611b6310cba73dc8a7a1876bb994162775c31f494313c235ea1499a638d1ef7845b47911b4ac8244700754623ac3ab7c46cb20c5709e2115c41d625c8d71992f69d887cbdd36d9042253dd62799556e2c904556f2938777307fcceb375074cea859527da66f731a6c5b7ba98008bb5
                else
                  if c < 4 then
                    0xf32a7e3ce840b046a060abb09e21b379bc4def7b31841725279b176190086378ba6c6ecdd7c65a5653b2fb333a21b34e481a0b5fb7a17cf35b4c129bd1b0440a1cd6df933769daf20fbf6405ae578862786b0b2d71662e9aa96e248449844d4e2860bd26da0ef2686b8a788e6eb604a22e585f9c41add4e0b52360ba471b4f326e17b06c16e3a0cd768f285d346ac47505bcc34991f057ee841b2318d82c6eef799a0947ba830fc21cc2bebc1646704dc08fb119c2b228374c672f4b8db82778118637df2b0009207d327f3d52a2fda9263427dd1976ae3b8a3ca55e911024364ec0b5291fd9beb3cde4463fce280faa2d3dee2ad88a979e56f6751590c1bcfc174ae2ddf819d82187e3618647c5e6a91b08201b01db595b2091f3ef366caa6099cda99e7f36b3f3a561c407db00f6e6b195e7a25400b9f1d939c5f159c5af9b7b59a9d0dc
                  else
                    if c < 5 then
                      0x1d961d3789ce142efb35d4b4cc25301699af0f8a929db87919e707b46cb0521f3bb2e27a44c12a1504a4bddd1beb2cc5c252955daa2caf1add810c1a9bc56397a195942ea7700948b90ce05758a948141fd2fb9edf0d7c089d76e8c16b867b1ae9e528be78f17876fa9355fc68ae744c94ef1aa46969be8af29c47c4a5adb0bd7ccf03c540a4e2c6c48f43a42fa09bdd8757e8de025ebead29c656277699296fbb03debb92e54d0bc9d81637adef932b294757e8b56f09e0e3abc4c9b2a389e18ed56eaeae699a9c4d0af61ab33bec4949b548678271fd69615aa56b6ad51c02d74640d8668a9a7b1951f0ec26f0f00e66a8ddb63177bd06a953214b8e81dfdd344ac9b6cd2990566b93d5428918e8ad8dd6a6c9da797a0799f61cf443d1c258d2729eee730bde8762b1e3b7e823a31db68a1c3f06c212bb32ac6170e350b7ba20bf94baec6
                    else
                      0xfbee60cb3846bb71abd8884e603640632c1f11cd6808ec26c578e7624e65e3cdb137cb84edb2ddb3648872376e8e7d2ac2a938797aad9d59d7c81af5dfe645ee45f4d55699b9b757329369672681478a4e49cfa22eb9343bd2a5d9030a421274111a1ab56879a85b4930a074ab679d2601a58c575d9e4c031b35e846cac6ba7b6cf5c6e5435d8de3471baec637a9c94a8d4526c1c55a31ddc9fad773c8417cb6c2e33021882bacc3d9e64325ea965d55559061dedbd5c9481532375c7458b6282ad9912ab8212a21decf0d30668294e5e74e05d0cb099200326143aab113c4d00e0455c63878246bb71b7321152d043811b16b50aa7158cb85804f46445bce657f891f8eeafb45f8429914dca281594db3175a8a62754b4f85ce253239a77f3f07174e6263649b79b1a8e459fb55f7bae44ccf7f974ed4c4ad8f5d5d951ad74aa51eb4d920
              else
                if b < 7 then
                  if c < 2 then
                    if c < 1 then
                      0x1a64133b13801464b3383bf095f6410e3abcef4df6500474bea4245102a70724c5847e8f82c0f2cc809e02ed298b06046c48ee98f0f393aae8e20be7d5aa2b646a14116776265b0386e3698077c73ed78681ab34eed4463751641ad9982344a749ab81e17ba07a5b2e2516d1b691b11e6b133285805009d6888d355e77c74b84f7172b33f352fb5aa85dee051238a34393379bd81a990eadba0503e73877ddb59d86a01133f3030685c619ab355aca787a4f6e745bb49f66c3e27350b436c5851cbad94dd9a9c440fc01c3f9e4f19149a217254227a3c36d01190c76d9d8d489813b0f272db2097d0e6a92e8381f9328467447e17dd550975262316c36163350622d56183be6b15ad0c6c5b4f7103747955b5035151bc369a47a92d9770c1f296b22e9599c43a824340321e078a486f1fb872203d402836a4b245542624992ee157549ed8eb
                    else
                      0xdf24c526f33ba932d58636c62183e4752d578e1866781ececa76c98a82a531b9c6b2ca4a7c56a9a2d12e304c395957a0354530b04e2694fa4d567a7beba89f41a6e2837eeb536939d0b790d7b101a752c562f83b94c6076a506ecf460e45b90046308994a01b5738e45a897710105928d12ed28632b1bc1253540145c40eb8740b91cdc6a018996f220a0a87f7540c389f66ca36bc5e5fbc502a1507f3c6a27f6da2a93d8c04356259e1ebb6acdc63110fab153204b2b46357e918b46b376cc68cb1993d4a28f0b3d891d248bc92548ca9abd89dad1415893b8dea1e8ed373ca9e8e81a13968982c5a026acd5a3b66c3dad5481cb1494f7d11899cd5c4b0d11091ee62601417c0a8287d5fc9aa8ceee0e3dea8996bb4b126ee232c885d7656dd8aa2953c1cde6657114a72e15e5b4382bcd4180549b006407419b75dc9458a3d8c7c773a353
                  else
                    if c < 3 then
                      0xec8dd35c85ed72de5576f55e608878ac9daf83c4b032c7dfde4119ec08e33c9f15accadc73240e2bcd4ace3bf8e993f570f15e303a259279ea90b81b8b33b20f65d399aa581242f29ef7d3a425753e5c8bb90d00c60d1f24883c2e13c22c69a720dec7b6aa3cd23c556de9d19c08352b3ba28ce5d2a841b4a1aa59e2aab65567e7c5e80057137c9a31e0bc27ad3aceaa06153b449eeb91a6900d694c0b2e15935dcaa00b33a5a4d510d9833673f7d2e652e4e26c085c8989b6dc7e32987001060388db26d9d12114c14ca28f6543a8cb5c5aa4d679d05abac7544ef322aa8bbc9f7e14ec85c53ca223d2268be58e1a75b7bba335fb0f42425f253d6263c35db658a019c64f8d9aaf205a5f158d9bd033e69aa63a55a7c5a738b5b3819094e12a8e74c05a88c198d90263a6c549a5a28cc2c669fce464e28b6e6f3bf22a4ae751c59debd150b
                    else
                      if c < 4 then
                        0x54e13aabdd30165539a7295bc5aa73a50aac9110da3abfac9ec7773801f2b9cc2cddea0719748845a65c6a8971d59ee819c38da83454bc110ed2ac09180a6812c6aab83609645e859137814a02b2697c0dd3689e4696df0e907db93fb70190d4ca069cdcd41b81504692b0710e217e7618a32e9f7037cf2af8c67ec0325a7678dcb8c7cd2ad8f98e3849e37d1821294d54512f3572f8a9a8c4d3e409708a5aaa51c3c1dd8a30e7bc14d782df64236001085195fdfca0268148b1db47222aed0351375abc25cd81774ea87bc08504daddd99ad8cc5f1d11c8caaf55f97f3c8e8abab0d47821a24df7a31e9f75414a5ee18ee30cd44172319e40c0d4f532aa59aa82f98c594a51a24c92c3b48fb63a65abc56f1ea0339cfca9be77e993350c5d039c404697c98a6ce062c48b94e6e68baec798842065691ad7258686d2b065773334e02f85cc
                      else
                        0x5a76867a9b1a3c92d1a9a48e333df06642675666a26d1e49719ea022d53348e040ca0c64ba49ed12668117cba01aeaf22da11c94c6d28f350fac7e138b2293edaf3a6ede3a8d01eabddce2d546b5540521ea35dd11749600f5c8d7bcd818169870074a3ae55a4458f7b6a679a347e046e2034f6ed5a91b0ee8d32930873016c765e99a45b98c5a3ca48fb47aeb7f368fbc1238ace847cc386ee074dae1bb64325390cdeb300af0d7dc23407ae47561cc16f2d555eeb7234978953526b8d104e3d698d1c4ddf56255c9b14390868e0ba44e0bcc0447c067f832b95ccc9cb02c20895a2e970885e06dc8a2acb6b98de107d1340aac6c8671fea1452d112d9155ec3cb9c56433be7e008fab6f66209f5091739f962cb98a77be65a040d2a499ed795500526cc6e34bb0dde0215030ba4a3f8da5a75ec4a8277626f2005e970ea8e26d2d92c211f
                else
                  if c < 2 then
                    if c < 1 then
                      0xa8e64b2c0022086662564e126ef18a0e3a690dcbbc228c13eca2827a8885a1d46ba6ca6c05537363b930b0fb52ac62289068e4e5b3f625b9836536995c57e601434803349082e283edd72e90769dd1dd8650368e0915442ab68e8dd123ef6749edb4d7ed2af339cade6ee7f7d3402fad014c554c8db1f1c92a8ae2958b4a52c202a846e2dc8c56acd125d8fa39607d54deb5b22d0ad51302f60280b2c5ac42dee87204d6cbd896706e439f4f69a4e7a1c2c2ad663c0e6ca284de9310ea711dcf749ca7c4ac242d0660999aa41cc094cbc334da3ca0236045648dd9d83cc3c4e3cd0d03740e2ef161fe72408d8619d6dd1af6ba4f031b683ba607bb9b2e85667df4b0e932d41f91a5a76646510d069c624696fa85a273b8d86a6e0c05c103a96b7f3953d9fb57953da371f1e7a2e2e96379070aa2d859d052c971f49d2d93e28a9847cd990a8
                    else
                      0x8a1f369306613cc6270eed3c0e30fce846f4c6825fb1bda6ceeb6acba56979e6cd28bc43d89573000748e2bae73f838484045a1ed4827e3c1001b864d017347345af2cf8390a994298747cc55f2d024322dca8ef41c2aa43bd5a34b10d83890a6033547d35f978c52faa78b13c41868896c20a8c05615a08a8c5e8a11d623ef83845c88494d78f62c4a806ed1b62a55ca1d9da4d600be4d51dc5a9602b6ca50558a6ac1bd21a539a66e4dd804bcb16eb3a6ee485a678c37e68dde2ba9aa3aded0f7333b29b7928e9a77b804c28d3dde9e515f193f848a1ce64d661a949507f692b4f4135767ef066ccad865c170ecd80305030dd3331b3111e8850a04edca81f3e45336dc1b64d70df2d730427e18db33354338aecbc3089e56c47a674ba2ed1d7aefcf0c537545215c6f35e5973a1f2e17345c9190ced86266467d5ab4c04e49ee13d01598
                  else
                    if c < 3 then
                      0x3e19c295692e5d51d53260655366920890430d156ba3c003266b453f64f24fb9232a72664ece2960ecd87073a1957874cb915cdd60abc958f36184384657843791b4c4d4b04cf5e7a532a8d9f6303907e67f68df53a43a2080c7e26b8c857983c8f5c3c4806ac176512b6c6580b8d4227a8610acda76aa14acee5b9113d4a4baace249590dc31c10c4d054ed91e86507e0e0d5dd99908a808bf309055e65b32e3aca3ddcf43603d2c1de7c78ae43e6a8452ebb98a062cc908cc239d9b3304404ef1eeae8d541e20b8cb8b5d97607dc688b4bd8f029a86dd7740b4f12e51d9b85b77cc12f0c3dee74c50e8f712b859b919e58b4b97e5b0ce2059bca2b36985b466434b00b04f1ee8649ea4079712dd2ad4038f2136cc43c1a9ba0b75f278c6d25686e044a28ac6a7e6cbde94e783b6361f6636d52866f550f5eb9a9c723adc2fefbad6251362
                    else
                      0x5152237501e38464ed364e0891c95ccf27225806afa11c12d244dc7c209bb5dc2acc2a906d3c4649066a41aa2add1e211e0232eb0498ef6316a79e1eab39370e4f15b966f77bb69bb2f7ac4d7b45e5738d230148f26d37accf206a7512645a98a67acd307d4b5b49dba5f2c75a42455e0c06c738a26d9b5d31c534c8258ecaadcbbdd312c471a26bab5275d2529a3172526457e77a8be9d96ec392240576b98b5c63ea48df2660394e380f6a82d27231e898eab865bdee09c1af25cf3071d78f74ea1960e7b334cb72de426f7d5bddcf53c6a09758cd65ec1b08ba91b9813987e74aa5d5654744254dad3a6a152c3405e9545044ebc57baf1dc8ec34ee34248952839213045b9ee919a68314f9326e202de9d0da85d2cb69abea5fc69834585e75a7597b80ce4c656d01472439bbe469cddb7b68a32f4aa9283c61a6d461ea5bcf2537c2e86
            else
              if b < 9 then
                if c < 1 then
                  0xad2da2214d5e5add4a6a12f83dfc936512ea56c161f1f644798316b9da42ac788c233726d988988015783393b8449820e4edf67363a1b661edd0b8274382bc19061ce946077200ceceeb13b8ad9022542f2b51620aca299bab3685a71052a5857bb090c978f7050f16e17273322a4ab0d74126218ddee311b6a67ccd66a09f54cb32c40c2399b1771329ae8eb400d5c893b8f24cb82c95f1fce53970c85d41200ee425715400415875308b72421e0712e1252c28e5fa298083934adc1d8a526e7c9ce36122ab46220c0b8b0b324b8dd96115ad301985440a9eb2bc19c4eb0f979254e08e224dd14048214452ba28550b44cca3310d4b338b8d5c8935c18021aaac5744569e1028aa07153c444b86e375dcbe2ea22f1baf9d93678823a2d86e49b83153cf3b0c06ab11a4591017a3020cee34826a74b69850480cce090b620b60e72e0776a54
                else
                  if c < 2 then
                    0x1807e6b185a970ee1a3af74768548f92591908460d394208e0ad001c6c0a1e67b75cbee6e8daf870ab4a7844a2dd7509e23e4fb5cc4e94cd19545d274a98a3a6a483ecc77c49dcefe61b82c1fc8d8a80f81c880ba82e020925583814d820da73564ce0a8bca5a7ac4176fb9b2f4beaaf0a2744241240cadb3437a37c95f99d760ee94b379aa7ae8ad30520c793a45766785816a5b6d9a942ae20c910f31b62c77513a05a193d461915cccc6abab864ca8060a892602da7750bfcab323939831adc6e50c5ce39323b85059716d1c1526ef39c99e92f8c6ad38e5cf556d751bb8a560e840bb1c3191fa23b38c4ef4efa05c1469d98790a6123b00579d615589b5aa3db0e4bd164a9e626ef2ab6e36fcb31263ab4a38eaded56fa27a1750aa72e4f093cec3763dd39705750e9d1d533e8801253f35269bae342d9786e55b1a365d30fac4bf45a8
                  else
                    0x49e07c74984e5e2121859a6df3528321b0d57eeba53b1c2bddc88a4b509c85618d4c709d2f0d36622d7c4117418872d8230062a1c8d41579a27f079ad296f7762dfb0ada0f6c33fc06e50baf57b032dc70f394927561179b6decf086c44cc58a2a037230e3fc2d06b441db327249f49fa046d0d88ccc6b1da5e60660797a4e5e87ecf3d35c42e7159eba2526cf6c1e6392e505a09dbcaf338b3182c52263e13b95d340e6a3378997dfa73571275b326d630cf86e9e728ad2b2a7b2564c846338ba456861e0aaa9c620596028ab94c4068805d2f9d51f26589e35c498aab5d4a0e9ce632ec79d0cc007459f0416a5645b32375c879cb71cdd7953abcdbd944f2af496a435eed28db07868365148bce519f0201a9d6018ae46f763ed2bd6a304a9f0c52d7582625aeba14776df426c2cb570a1539ca172510c4a9bd64248fb49436f241f21c89
              else
                if b < 10 then
                  if c < 1 then
                    0xb662e4e1495a097c734e5f2cc01935de755a984b19e1aa0b467758523c0246366295e2485baa0c9f3bf4b75f164d596bba41c9392e52aa89e7409d2bef9c2a9f13fbc4d187056516b10d80e20d145637fb351b023a20c6f3c4e8719884ef9677694860d9aca515a2de262b1015612263ba8bcf27a2521742447e6de36f18b5f5915735eaed03c8a41d2da3abb7bceb36872dfa8af9dda48ce1dc0c7a64bba99328a7cef34f65c6dde1dba25895babd9aa6a599376155cbc45b659cf29c6e28faa023e68c373ba874ee29e25ebaeb023d564663954abc74d8b6e7d05ea9547aab59990247f06c59cb1c56e0b71cf0b4c072dacfdfbe5639b6829b8b30a23d5c8b64b3a7cb65b15a6d61337bae049005e1d68d5d0c14232bf173c449ea0a48ed7512cea5844cdcd2ce3b14b2c042bdd1f24c9dad6aac1d9861d8cce548e74d8259fbaa6f0d623
                  else
                    0xe256a5519c061aac1b82ee4acc3a399d8d6b1da6bb576df2a020646eebdd4c389dca36d55f60dd0ddc9ebd3b5bde8257e65dfc0751a2837e70a74c6409ee4518f2a880b80e6693f6a7ae56d10dcb04949b19679f0c6e20a13b3561886425ce10c4d0bc16e6f76a288b42e74f7c70e6028ab4691265643ca8cb46dfdf378fcece891b382c2593d9a2fec680e8a44084d09700b331feebb7a39a24b711a335d718ddecaf1ac30da0454e27cb659067257b25eb51c71258b07d3dcf0656972add33a2f1d9303058527136bc42854036d86b34e39d66e7be4267429c5a6b71d77317e761d8d5d952e104cc816b9b6c51240ce89213e4ef2cd12f302973db7b81c5569886e7a883be9684de3e0d7c3c916f0d924efde227158b01abb736488cd9a55e41809b248b552695a36ab2d5daf7cd442398dc2adea6459a50d1bbb8b1f2676c2f1a966e32d
                else
                  0x4952d22b0e69d2968a26c9e90069ae128e27b96ed926151770ed9a8f69bb9961e652b7b92fcb609df7f3039daea08ca6080eed3d74c260339a36c3ac868a9777832418c394e9a79d1708040a58666a8ab1b42534e44838ee388fe85970c735c5eb25f610e070ae6c5c766214e7a0d7e242ed1ec54f45199f6cf4a73a2b7089621edb3a2b66dd9d5e5a8361ddd59de756f2fe27b3a6d79ed4f8813344b0c8f22f678031155b37148a8455455f21732c74ebb0a1d25d45b4b2679a0d7b33ca884f35186ab0bca52d983182966984c86d52388144b1561843de7b3d4cce545eeb79ca3dc1ba89496a16b0c8a859f80733ab36f669f04e6ab71e4003a639f11372c4f98c80cee80bc4b211ce2bb665b3c6549e0c8a0d2e7e2728638a17742190c839ee126adb37e35f0b0130e9caf38cd1db6e18f11b5ae37553072c4e487205a386637e0d91164
        else
          if b < 5 then
            if b < 2 then
              if b < 1 then
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0x9d2d95d52c5c1e96b4243a0b49e248b75673b8a20e56d32274bf0b7e1f110877c101685f47c5db50b6331c3dd41711f6d6de48d609a69e267412a1c66eb0a567677cd422545a8dc2e46087b7caddcc3e61e307da18ccd644b686bf2cbb78505706d564315ea561753975d502821afa096b003920a7cc132ce5a0f0c359fc8a716021e0d89dacf706bbaaecc0af5d801579cc5d83577165a7a9a96a857e4cce9eebb1bd577c368538363900b4474986d6a952a80f218b3b26653b067471a82e45093c179a68ac9550da159a492fb6944319144f738d8ba3e677615956d2f9993a31a91810dd9c66a0fde26d5382108ddf440b33b84280063e6873628f725a778f34c96805f208c1ebc3c779019e75ba16b26a9813099bf7d42600a5168b96d78ab572893f037125e6008d33c07935e0c7362a885aeecfcded16bc64ba7ed0e087381a0a2ddac
                    else
                      0xe479b3526e8e2d4a257c0ecfd1475198d068bcf01a9484fa25ab9cd17e9152a54a215b281a1380024cafa274793c18fc0843990f8a9fe831b7b951d6e9ccc1b1ad8b324edd12c0fc1337aceb05cb4da09f784dab49e269d1515e5a2490c120e0d5e41e0e8ccbe8a08474e987c4b33b3cc3538ac0f5d72d50840d9aedd9700087ab44f9708f75101f156a992c46ec6ca9b2c7d30d11412f8bcae7be5b0b124339cae9f030df50f66d9163631b763be844978bc4761000174b0c03344bc620fe0956685c4f06bc082193ae8084a89d74f311839151efb96f27e47e247da2e589a4962e475864acc2b29a2d86ba0cc45ee6852c72189ba2e18003b035a3a48ce61f99d7c106bb1a7843bfa492a3b0dd8188293d3e6cb6bd891c176bcc0af33f2514ab2ad906767cedfdc613876e0cb2b71383b5e5955d82b0249150246db639ddba2be6308c019
                  else
                    if c < 3 then
                      0xa8b72609cd2680fdf4730bc2af36526340ccd20ec3cc64373d261b0666dc72b7487dfdc92a16df6b087c47c200411a02bf0d8dafbca04d389f254efb0d63f553405064b8b6a409f82a2b02859ca9c3c7364348cad113d66e7ba61047807752e19b842fe94a271adb9f2254ea3aeed9d586588dd6e004b255cb1a58039e4d28c628e7c30d30a742db5aa28e11c782f95b10db1b8d9ec663209168dc1f21b933ea8746d140073631b8a8fcc85aaaed20895b575942a4a66540bc82ce89364c9203886e1ca44b0ea1a07775d6c8d5c71327b81f195ac05c69a35eba7629babb5872d4d4197368de44e03c7896732d018556a7ab297b5b6d3c53c7b24578244c7c1f299d21f513f3bbbb893bb25b6730c3125e7b821c940eb544b3a70e51949212fabacaaf0a5897ae03076b8cdc64f9fb054a8559de5a6e82db78a131b7952fe5238848c1c1582
                    else
                      if c < 4 then
                        0x8f407bb80a735cde49288894765ef03e4af738164d8e21c2270e768788a8a997d152223b8e39286e9553e3b3332c4a6c40379fe06db63a634178c0abd8b1b1006e466b27a1c80d56582aa1be6e574d065aac7677a5721344726e810362c15808d0f0dd3af94346ce74207acdcf3141454a8f854bd7d4511073b49aa41719376e9f259399bd4b7262131109e0180085590a42770f45314a4ac52065ed28652c1123a55ee988cc550fbf9836595e64d0af0db674dc8a2a962084441525c5b0846141ad74d84aee2dc9c003110084f6f8c9a888ec4a9a0161dcc94b4d442abae41592a2102e5e09aa8352b540f9a870b1305c290b447ad42d4b8ad0074a8686da7fb0375073c3cc3a5526885a4e7d3280780002617cd6d0456ccedc2387f17809b4a5ce6c103c4e6165733386d5cba21ae827c05b272fbf5bd901f0b8d9cb596483707cd66bd14
                      else
                        0x311c8688c9548df35553bd98c59c75f1ea8a6c0b0fe115726aebfb94de775a1d471c64308866b88f34506f2dee7610b68c65b5726358bc239594bcdfe896af8ab4a210898420d65b1f2d484702ae26d254ab604c14f4611ca3f7660624ba409e371db157977adc6bf36047aad8401ce4fa1e4ca46812c314573937c4702b6bbc92ab81d1848b64afa688d17b64d38e899ea9d9b8c1d05692d82dcc0b38f95f34705086a6ea387213e8bd8ea01292a5dac92ad1233297d7e6bd184f824b16f12520ec987141296ddb47676a60de9890773b63637bb1af9a22795bc23a7ef29cbafcd597bab13f3401db4f52631da044697d3b3526f7c769f736aa31b78c27ec2d5645554cb3446d024456ce988ee4f31a8d4751282d5282c063b4d564d768cda150f8441f05d3e28d1d09db530a84074f97cb83564a9f6e61b1fe5b4b2eb779de7646aac8709
                else
                  if c < 7 then
                    if c < 6 then
                      0x5273eabb6822794e88c6e8af92ee1dd112969430a192642da354489ac9ce8505b4dced8d39a8b718e3cd335e157ed2c20e9305145d9885536752db4c10a8274ee2fcde3e2f16265f86ec829838a758fcec1f10a8306b4cc14bb2b5a1a5d6fc0cc1c2fb32a5edde95b85390a4f1a02a5c04e1964c0d6202a3d065dc6f93415a0bd31327c8e6de68e5d31ee9949f36dead9de8000a1b6ee37b8dbdac61278e38a24866a0a8adefbbb35d7b05722c9e1fc10988fc78477e9bb5fcf54378b664fea918e55e4f72d481c3e011bca5b683eac2c002850563137e1b3599c96e3d4a0de233edc19cb590516810073c99a0b8e9734f400e2184b90386d0b2a07215609c051a1f298a47701dfc0b2516a2454041baf892a9029d4e43d4ec4a6f2c4ba2d0a2a154f3ef8abbd84add0874303ac410ac28ccb809cced37e1e47ba6cce78b8aaf352e6b3c331
                    else
                      0x930ce8a7536b2b62a586e3b4cf0b2213152e3f552c9b38251ae99f08501a6d3e5c32001c2b59a82084aeb19cf19996f81cd51504e5458b35d27e198680cef0494f2e72c027cb5ad8ea89d66bb56bb541addd48322d4ac2badcf48aab560034a800f8d0544635cae80f79963152054255cc2cc521b2d33be66eb3dbb4e671d0c6609df9167f62b600fc12c62cf4a0b5b7bf6299a143055c91c190c4d6b419a385d1a3d6ecf83486e715c3d60801b47d0adda687356c3ce1639230262433ef9b0f10b129dcb2917cfdcfe3ca08d76f01911048d0b2e95826e0ec780517c26683cc4c449e5e412d497b79e6cd0e6c41c5a4bb09cda85573c8eb953c416f40dcd90a1eedcdfa37eab419de2da80ad8f6baab7580549d6b9a91d6d8e2b85b9519262c759a35e8f2f736e96889f76c9ac53ae44a9964e5701f3b86207bfbde3ed394e7456f6f2f7de
                  else
                    if c < 8 then
                      0xae9bde5f9c21797d1fa20473a6b8c1a88080eda3287d7caee9b4694a67ad60f0179156e44643f4218931d3935cad0ea29c2e34e50e28c99218e22242625313ae0a1a1370f650831303a0cad1a82f78e2a1378df03ae95781e1d74126ad5e375fe58121e22deadcc1f3566c91759c6d44222a0353ae9f703ade3e45b727f5958809437eca747bf4721ee286be412c81e658c0dd39880c980a563e55cc908c2a3c600de3c3b9bab05d7258265363a89770c4de183bee98c48e498d715492ac8526b94b49db6c9fbcc639a2d211e59a4ce62da7e8ae465fccbaa9e6bb1c28ef0a40108831620cd2c1a04d4dbcc2c847ab1a54c1b490ecd84efa8d3af497ec160b50f8da781955360511ed7c1eaf370a8ad3caa28d0358248197426f08e9dab169e2b81c33371c41f3a65a9170888948a3495c760c44f2cb785f41156f8a83afb5d2ab52e7a150a
                    else
                      if c < 9 then
                        0xa64027e2e55061998dedf74b34cb8dad343357cd24c71d4cceb9ddbb9714869a578261346a4587e5f104970c54c53ba91eecee525ab0095ec81e5be707a5e0c5ba4d02762bc8eb6fa703498c87ead26850ecc8ec55e165b5560f30311bc15acdb85de892b7b161f05264055f634de21fce06b6d3966aba2550b1ee70ab0746fc500e922c3440d125f747bc96f2721ea8da62d7522905c904a50cec10f1c722dd06e722d5a95f475b8430d8312d97ee4d254cda199b7c9aef0070260c0e542742c1ab93da1b857b8b2bbb81280d095d7d9430687397c2d7b37edb5e0660964561e5885ea58f6829533e827a45d3329c0da717e4274555cfb8dbaee62d658bd289ab6d45d94c40d3a36d92086918112ac91a10f7214e43f7897601f15c6561951e36783c9c236b835b1ae3ad8ee204672194d225ecc72f023ce36a7b967b582dfe0c04e59971d
                      else
                        0x9ae2b431e49c3a8eefb96c0431ee87011304ac91e967b9f625444a1b5a76c298aac3060d8908c55e9ee8b21514c683c3b76178540dafb85bebd058d93852534723d1df81e77cbd34e13856ccb61a019d93a74e5c7dc1e993ac4fb1270902a4414f77b9e68477c719de7d22091cb3bb89f9bb516d275a7629ef02cb05c242b2b39f05f2eacd6cd1e65d58dce44840c4a37d5ab0267a056378d09a2e5c22d8a00e1cc84a7e9c5939b300b6f471a3ba70c2ae7bcd97817551ee88e1403d5a18316fcd090618007968a781438875cb40c84c3b4ec1acc38944467846ede3129cb1851bb37cf79c21c192b3e612cc95b83df1cabe6d5a0095b85369496696e5905742def5e9f9b5413912564c286ea56fc940a579f72e71452368a756a295db9aa48b15a23476e043717b432b66162d94769e6507bb06e3f277bb907d2740342b5db130bdfba2089
              else
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x2289fbd53c4af326435ae71763c5f8d15b2f5a796932cdf2cd3aaa61e7cf3a70b4b6d8e580720b7f35ce4ef8e1b86c8fa68a1189489bf28407a0ce657acc885fcd961022e3c5f43bc3633290fa32ea9a1894c85242b6675f51a06aa0242cd770b326970288b44adc280496bb551d0557112a99b48300b06a5e2cf223578943a3102ceedd9ca59a19281f8095e410d028e2b03a12f531cead2e8b1b1a9b0f18375acc0cf850c17261a82d79bdd4977b465b8b0c80cd05c5f07c923829cd844816c2f029c57047370c2d2758877996f75a3858c576916b184d1819996f4f1cde2cc31f99d01d5e034dbb4d8239afe94d12818dccaa8927d8ea4d422041de20068cbbc9c2275435aa39ded2a3830a5b3fb8ca94356a52cc9fba900b32de03e142dfd01e7ab8d66d3d50e9e0b68e628d88d9dc819e8b2a0377ebf2d6dd417428e1335cb421da90e
                    else
                      0xe68c491f70673c8d6e8df31f9182c6024f092d290c364c959f64c08722e9e29920e2b7d7df7916d1cee0c08f1121c891c866e55726a30140a3416942ede056303642aac29e240de1a459a987a57c5cd206e402e7be70a604a680dab3ad0eb06d82499dc217204e8b9bc28437a826981fa775eb754b7542a0199a343b92df313ab53deca6227d706d960f8caa708d80f75f9b6d616bd62c225116a012353325e49ddb2c518645111c9b13729948f3d4b75021e451aef193c0acdd8afad008043b1b819e2a8283b05221bb334d308d348d170065b211d4db5aac1e936b71618d030309e3813af7d512b479abc830a29f0211fe2d811efac662dcad2dd13f60539904705a0b57898e2f9383850ad049916934279f3059e093665159737b7b619af16dc414ec87366f82d559952790b7ee26f99d7de472796b06200f1e1e6ac8e901895ca1b4305
                  else
                    if c < 3 then
                      0xbea213f0cb2ee9232ff2939fe9d7966d9378356f25da07dc53bc66ab5a566671814b7e9b6a131ea6bc9dd135812cf407a5cbe75516e2baba42de185e4d43caa84588c47f0eaddb7ca92c44591b1e988815da76b26f51ee47389a9e9e5c0c1e7b9adbe5403db92686b7e989759d758078a36a82bd2aadb6436b1c8bc3b442ddbc00e90bb630fd2eba86c2eb166797a06e4589e92c64c13346974c402a3dcaae62e0ebf1c4f6326a16407a524357e28f0ed65ef081e6524a8af077f0c98e7e563b6275ae0b420e1b4a7b3a31c8309931a5f2cd461e65931d9eaaf9843d6a2244b523b2e3a25ae63a9e87515c098b8cbd0c4c7555a6759b228a7abd60654128368856d41e7b0395c90b560ac52110a3c2c152a22c51c5ab711467348ac09ad4bea4422e4f7a0f373a7d4e18d880ae78f55d963b18362be3b501de0611d3407c932a2ed4db38d4f
                    else
                      0x10b3e126b79612d728f111aa23020dcf6b081c52e2c8d194537430305b1fa1334964ea79dd276d9337a040d69958b9b10778b7db7321718917d7c866b57581b21694982dcb063c5689152c8b3a35c8d61ecb50af8db76b74d80cda1af7c2e98d910e34936623e0c7f3d19081e9aad19648ef00e8738eca6e8b340a0541830f932b10e482be1bdda137d60fb3e256831aae30acba4b270471dae3a2d8c9920440ab1356dc61d160a12a72482839ae117bd3327ef14ef852d4adaebb46bcaee4748c25dc76901d224ecb1ebe6a6a91a649af39bd93f77df0e26b64b5e9de8eea4154b85dd7f0ca1cd5e3b4aa84a783245c14c738c3201e974762a13bb18afab949a0d93e2369424e63b570a095ad6e88aebaa47858d19c278141778a2530b8242ab000bbe96aafb9c2bb18b69c70f441627750af8117904f2f8ebb4ad9dea2bc8e81e039e4cd4
                else
                  if c < 6 then
                    if c < 5 then
                      0x5ab856597cdb324696f2cd19f2de28aed1df51b71e8ec0920f14060bc3492af5684187038c46862cb7512ae48e636a890308434613a0e525d19de4b72954ceaa168e9c19e35681459e97b414069953cef751b64a0a2a27bdf721ca02902149e090ca887a286e49eb8594250ad460dd041bcfea00f3ae44672752ec51ceb40d54b55e3c6728052fb4ab36c2333224c42a9872bb30a3ec2350a8ed84cf7e26b1427b25afcb35923e37f068180bc5341a37b0ca418e15256dcfad6d807c6519c8926a523ac6126e6e13242b7746e160c41cbb65e82c6417ce2dab24a31c6cb4a49aa50edd04ea998b89c94b2c8a685cd61e7ca3da485ab4808cbaaf2b8465bc303e3a2802aea73f84cc86d7195515120869c532cac4e9926de84ce9dded5ec697c4de939705299e49a50a69c2760efe5546e8201c7cd2af8b117e2dd5bd1bdeadf2f4a9333b289
                    else
                      0x4554603649ac8f04dc8b018f3d97077f08a7cd72152fb759b9d19a3c4992dc2727914ca28a9a5876744f1a5e9ac4557a750acf2e1867b77e8ddae55a8d954c8de2537a5ab9abc3210a0d4eab9c97001bf5e4be12a76aeed024e4d406f097164d91dbb9dd5d814ee939e0aca402780c90ee8d01f4c4345384adb4940d07a76ca2818778b01cc4a1aa091b370d9d7568394dfc84731ecdd7381378157a4a34ae4ade7a8c66df09a7c5646bc20506ce8157329bb04f04160181c12ac739132d3d283e3befdb90408196e5c0c37bd8be048f8e65878d5ab56a4ea198257792959177ad928ae69ac8426364d3860f1f9877cb85c188323469a8650b91f082c07040b786d93435b8f0f365b04bd5f267cb72b327de5391331a0d43cdca302aed53987331d1794abf0c8d35bce8841618042a6e154cb9b92ab2879ba709c4d9b12c1d49e66c6cdaac4
                  else
                    if c < 7 then
                      0x829a068b6ca170d1c9384e578c879ae85b062ade0e00644c89457133c0cc8e4680a2d89061bd9f4c225abe81d18e2b2e6aa3b098a30b850855dd501549fd6d62f97a776a564cead75b26f6a8c8a3af52e999e1d23c215adb8980d81ce29cedeb7c716c577618f04b62c2ec9d56fcb16e41211ebd88be238a432c431ad9d849298f81ff323991268c728baae1cb86d6c1f0978d7c6cd73534c72de494d537f270dc866dd7b3d7cb3b7f5c95bc958c897162b71a8e429cde5d99c4600cba6aa082e11909c0ed3040c2ec809cccbaa2887e059aca3015455ab93687842ca411d6ed937e8546892ca74e79dd8e7cf30636327b130b9339d07f25a900061a4d607b955e023f561195ced6cc50c2d9656c9c0d133ea3b01e382462c689b567dcae86ec1ced6a6810b3425aa33065329d4275a37b71cf25ccc02a4f15671e007a0ae9c180895b7c8c2
                    else
                      if c < 8 then
                        0x4099a2e055770113d58c8861c2521107401eec2a440d392a413c422f8cb3ae88bb542927c74f16b3b95d61ed50d1cece45b93c7e5218d3312f29fdc41c38ad5388ac992142ca0349add9e425616fb4e5f3e2c66f580205391d9c4dd57a4a0263b38c4733c62971ec7682fb0802b3a4ec58117f6d310b63c59c1b480367a02d8671c7ad21b2a64064e5ea6b97e8a888b3a9d663a43d1e03cee39aaa99148eebe5b056e26c8f0a60a0b5682a11c421098707f34ba5d8ea1804358864f93ae1085a3c794f142c036717bb1505444b4eacb5b48f21c02072795fe886e4b5a1937b7261c572fc02669c8143218b24c4767c6fd18cef362b37b62dde165b3c6a11ec6f961a0b4cd0201e693743c860e4482e1468a86dc6c1b110c9460e706f27e1e9ef8745ab2321a105125a1887f0c1592aa339e96fbbe75c2e58824914b6189b683d5225ea35989
                      else
                        0x947d740c3982072965646648a26d92024b0ab64ca48281e089e56e03a62e9aa0f3b779de204d95c711533966835c1164a0b32db57e12bce9ecb1548623106d6492003dd59f06d9ed8bca112d99e55f5f25b05519a07daf0a16712d187a3acde55290dd55393b3537d32228b390267a65caa5e07c89acb46a26fc512f4817717451f2f0e69cb7fa95f5058c0039113089e4d1b04a5866af2c9247bd1f9f6ba52fade41780fa643c64454af8b5b23659a0f6237504e1b8d6bf0e9300fcb166d806b2e70619dae002dce9428b7c972e3761a3890b906e6a2da2b26c82aa5b99b8d0c487b031e94b43efa04666ad4775750478760ab2c61b6cd8a07cb9a232597894a0de9e9eafa9a0d8d1644f9649322a497bec7673e0091cd31964a43d6c9aab3a24be55e540d89baeb962b3181b9f036d1eccd59a78f15157dc2df89de0c0ddda14bf0a9cb76
            else
              if b < 3 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xa98259b8e8cdc0d72da86d1979873960a2b94f41a2ce7c4954211e10b99355adb75e35def379caaced55f7df245f754c151fb75aee269a77b97340dbd056392d1168e64670b51c36c650c088722e750b6a4152622c046462eb18b324bc410c8ae448691dbb6c4144e03335b8b7946873f2bbbc4ec857d22be044f3c8ca41d6b6d6cbab7c68025dc869ecb4183798d2c433a34cc79fa807370d8addc3efa798a88ed5652837950d30561dd1e91723169a2501482b8354e229610a0f26f0ca65f7b49765d1c1054bad25d5cc494fac1bd975e78b7c918c3f15747442cd682608c55499726047ac2a6e6033d38a494bca07ef69deb3ae764edb4381869e17c2d10315ee97792ac9c6144f98671da92263ae12383fbb4d9974f6b49192e8f200d35a26edba8e9e4886582672649aab386e683b9b9b9710b261b0e59ba3b08614ca5830cf3a55de
                    else
                      0xe934d86c44637b3990af40fb7aa33659bba25674289613eda1eefa966ad41ec1297521924acd143b54b53876f4141038545e82eacb44a1baa9a1b5b19c12f72066d5da230e6287ed3d3768cd61a19ef92f6d50397ad91b246dcdc9740f28530359d455c4c8d7096da771c26784842d20dea0a604ab9cb276be1445c61e6bc629fa5865618c1659a25bf75e3b4ee9736862961829595666c004222a39de593250c687a7aefb79be288dc68442cc5c4abeb394c81421437c8c42b491b0c3159c689dcaa57667f8151b7092d4cf2c2d7c7765db49238e2510c1e25eaa8ddd62f3854946778645cd3803a104e16ddc7c0e81681afacbb121b4278d05e29913aded7332947663d75d13419f80722a18955914c84e008ba58779e26621e8c8eac37f3bb83e6903a652ddb4a7ba2110d679f0439ac8b8c5b50756688e738ed550d7023ce16f01b3751
                  else
                    if c < 3 then
                      0xc3a72112b05e8db2ef52030f761325375ef34aac28818e539a7eb8ce5986c86bf7c678bab180085950d869fd6f1788b86dfc1121daf62107d212ab19d2dd15e3c5de7daeacce9b97b063f20b6af5021b7365024da07de906d77cbabc392aeb37e2820fc32588af2efaeec8d4d915f35427cba95b96d4b5837a7957079c261e31c709333098385dc8325e3e51db7e9ebc9aeea1bd21d9accc04b6a44628076406715a2613b3cef559e5c5aee199c95f020660b8a9e3766946d9a83580b071fc4b376eeb321cfbebc9e5b5b3e359099de7744111338a1255c933178e9f768b5f3e5f84ba352339f6cf0d8f2b78f5a65779d5d71c67acea0144b0c320979aa81d1642fbcc3808aa7e685e3f33082a867591106a938d9e608c0fb088e85a753899e30c24477d675744cf18cdddf4c581c6e8075b99ee61aeac9e498ee9bb584d25b01ddf7c950f7
                    else
                      0x7cb861bac13332ac99390e8d7ec32ad5fcbc224c82bc6eb55759b9a9d77acf23882f556e8348d73e42d5384e6639e9f0a166c25a1cc9631c2b7d82a7f1811b7d886e50108a126d00da343046b9b23953646f0ba499a7e65d9d70544dbb3e7a512d9f03ceee239270854b80861367735da4aa6bb8d609b4280a35bb8e60874ba8609440b5d305e46456603f758e9e2b764e67e897ca3239f729659b24b38ee0160cdd654cd1786c24df7767dd3a0ce11f22908553aa4d821c6d807aa08fe0378e4324232245fa0c02bb903b357a89d014dd49e1b2320106f72cee3b5c1da75d7ca1283e3a76619b96ea828941f4300ab8063734c6d6986da38a655d88417d58f07147f133cec4d0d8b11ec5c5061b55f5d7aabd82844ba8b3284eddbf33caf99db384f513b614a40a16366775a2e255eb3eb85c6c62315146273ce0a6909814c3e3e7945b02e
                else
                  if c < 6 then
                    if c < 5 then
                      0xcc8c5108ad1b386c4a94ef141f16186a95890d8f3cf171a794c8ac9df6f19462c921c67b99e6b43392cb96c648345e83dc6378d2e901b9f7ecd1829c1cec755c52b61636764845e3707e51003a25a9ebb7bb2761f117a2ef80a99cbe2852c89a487abc4f51f5a4ebaef0c069aa7128ae099c39c675d78f2be117de150e92d982370d69a645d0e795624cd56091f131cbf118e39ebcc34a3e003f13f0d0600e615bcead56963abda845b08ead794bed1d4ddca8908804648bcdbc540cf518e405516de01885c33f88846398c900cd681678bcafcddda3905865f35e54cb47ca4b49b6b541549346db21108d9735c53517324bbaef4ef98b68d0d12861a1a7f4b7cf3bc1dd93b4f7b12d42975cb22c8309facd6de011c3216298edea7a27bb9343b70c83d47bd3a8bb02125aa84ae3a217c037d581f9e676fbd303f5d10f38e69a96eba8a2d33
                    else
                      0x710b735de20edf0aa23e261deb5ec235e2e73ebe5820b1d1e8e263267312300c89020aadb73cf45efa076129293c942c4d6dc4ce936171fbef05ae58167f1170957ace60e77d48a0e21add2a55a669ae77875448f2135c99100c393ed276a9ce417920a396d697131e827d8acf7422e685c85e08a7bbbbb4b1fc58aef6a4373895666102b0cedeaac6124ec5c23fc5c1d4546c6e2a550104dc83c245ecdb9cc105da6cb7d18ba36d51ac6e8dedafd35380beabda274d588a9d8a4b832ad4d1e34498a3f065e346611f6edb87a125b26d5c04a25a9c11a6ec390b7773100825c6f882bd5bc4fb48af46297fbf39cd40768967e0dd3ce6764be96b1929edb0c5bac06b48f5ae7170a228c37678068d31a3cfbf3c6a6b28af9904dea977cc5811cb4a5b07e578e7762ab951aba12408faa0c51af2a19e9c93af40b9942b39c484ca34b1cb6654a
                  else
                    if c < 7 then
                      0x15371fbd0606f127a3e920ab7cbca5e79ec896453420996a3a7c5d747a5497446ec4220bb441e53b0b143c4ab6b190a248fe1ff379093195d2de1e41ce04892914970c60b7b538e140c7eaefbab136b7452b72347777efd33d6e9cfdd7e42583f269d53a7e84ef44ef3526b930b2bba373826492464b6b86bafd4341cb9e1f8702a330e5cf161d01967b15abcce4d7449425a186660e12b79256f4cac1a4c5d05edc89be09b63401040c0a1980cbd963b3810d6c59a2e90d9d5f7cb0cb987855966b45ed1e5c546a313df41274bbb5c86ec8282b097aa324be7214b7a54eccc10f089850e62ce30c6cd2b1160fa8df1780a4407b87b545a09ab737edd5986491feb7d326317ee46971267521e167f0195782bbc6cc0d33c313ab041727c65ec85544b724a5314b3bb9c68399033c4a9ec1b5e1b21970b3307dcaba50d6e558f16caddd9a6d0
                    else
                      0x83a1a145a3f75f0b55d489a2a64c8e4a55b999b141005e054d0061ea32016f0e4c115b46a3c4e4bfa46b8d428cb3898975dbee5776dfde82a4a522b71f5db6cd114e00f49ad3749ce259a149401cd6d9fbbe661295beec20f6f2ae252d754be35068abb58e53e6add1407089a53e2d6f7c6927b691c4d491e0a376723c424281ac255363a60662ad9701576cc9b60d1c72491156b8f626576c0ee9ba376a627b3bad6431dd9b30c86c7addeb82d9a6cb5dcc6c108803ca6c0b8d6b01977c55e482d695de48a4e4423881d04f433cc3c3127838c4835d7efab45f0faa3b97e4626d9ad573ba2b3ca389a9b1f887c4eb2732c8812df426086b1740ae8b7931331699f303ca86ceb3df3448e342f1fa36bbbc0ba3e17950d280c098a5a74826bc9356d9429b3ce03af93cf0255036db976491f154773163902385fd4d279cb0cb2184099c83ae5
              else
                if b < 4 then
                  if c < 3 then
                    if c < 1 then
                      0x543176b920389942e2e4dcf1d89c29cafe5a1493bca9b6966d4538ec0be136e9f40166b84b4644caab608c08f06bc4309c4441e0ac92afa06e4c68b6b821cd3d69c279b4f0791892e35d0fa16c1e83971a6021e7a41dd805fcc6d5423ca00037c847cad428787c8b66d1343a2f49f6e0fbd2361b49e30280c86698391d063e67206db86260a1a96a73318c91aa53c289cfbb570b0b564257ef888f3ab534f404a7418e0eba7a89fb2ed6923252d18f3be1c112480c63503f41e135bbd7973d0eb53e6a938ba6ac3d939a6af36865b4380d21748d8bc9c1bcbe3ced85384b4884dd59366bd3b3b58dff0e327b3cba8578d1e7eb65071090399703002bf1a3a2cdee692f46993a84f6c1dc5339fc6dab3edde1ce0811dc29c2031568be61c407ef2433f14addd9892b9964be4c4d69878cbb5890a401c50b6b2a459683188c6a6ea1848b86d6d
                    else
                      if c < 2 then
                        0x2e138d4a0a9df294ea4f97944785532910730d3c2eb446a9c69ed23c5ef3944b5a24ee1ad55431104a1e8c98d031d2eb9c2ecbd33ba5a603f3128dacdf7a99da632b6efa1ec9f0d15ad8bb2440010d176f200381c0f1c42710355249858b3f270fc9bc3637997b2c3358d75b0c94f43f18875b5918098a978f3ee1a84683c00d88b2973908b3e0e9f5e411e88f708b566b75aa4f02f84795c271c2ac864adba394bccd960f4429446e4c6323a8e74642d29cde0bc0968716885828155d71d1a988ce1703a6323af6994762e6c925e78526fc748a865e2e71e8a35cc2855434dac244951f6957bc65bccc69c6ecd0571112fb6f2a142396a19f4b2a145b75f514c9f50590c9f016f16cdd28c66d9814a42a0364a6c3c237e1328bee88608b89bc21c937bea3e7c9f00b0224c165d8b92af543716a484e01e28e3109e159b43d025b728c20737
                      else
                        0xee2c2be074b1e41711e4d21246fe17b4564d68d329a3c9678cca1414073a3f1144401a26df4254a73600286792ef47a390ae1e01e0032489758baa9b9c356eecf06c287949d9edbc0e3762dac2e69fa9124046a75e8c5cc845e928a2b8b1d9da3c94cb773682f158395ed0a83ac8778b1271e619a8b58e318f7b4e771e7ae7b48161e8da6e97daeb53e5c6ceb2cca2193c9a24b1d72c28e2069ec86def9569d028ca11727342f9d142b120f2db8b61699a4dba98784ef93f07996779ace3c871457216bf778d380c9f8aacce20eb69baa3345997ae1366024b9a741a19d982bbac79b8d36336e54ea2d4cabb8de60d8266ae5ab927589927238da75871ec1c79b4578f0633c36a310edcefe8bd4e7869bca7167c7c3513b13b2460e76708061d7b7a0047c8ee2f55642d05f785bdbc3a8694d0d3d3a801871489abd5e285c5c8b790a702cee
                  else
                    if c < 5 then
                      if c < 4 then
                        0xa3402daf2d806e1e7b2b78c12a89f615763c4e213526691baac581838c0ed0da4d7303748ea420c1ec2337ce16195aa53441a736a9aaa07c2c577bf5ea60ebedcbde3c9e3131214d7427819a0166a471079b240db95eabac3408709c4fc6689bbf55c4b0a52d70be373b4703373313a30291f059c45ab26a8b75a5f11808ae03035dc4f4bc1794c573ce0b30bb64250070f54e8abd46070ec516998519312e4868017d1a377e65a79a5be34b24481d368a6e74905e7837c4810dcbb821c40614eceb41ed6c1d90686e8786bcc6e07abd0d8eba1a2894504b0433893edd800f5bde0509551ebf1846aeb734e3e319065f854d656d79e712d8a577b2344d6ac444d6c7aa54c9e84d45da70578003661ee2f0aed1b56d602b9736c21273e05f5a5d0120792a5eebd35d9db05e56a67e6b19fb861d66b5008c1a61fb052a58c5bd21dd4f46f5d69
                      else
                        0xea9e9b71a8e28742377a3ec5400edc512607d049fcd0e90e1f6c072990b5eb34fba7c3a95aa7edc93ebb26d1e34784dc585e29b71c80662ace2a3c63138ac2dc6c0a943e12d5a5bad2180dc6baf3041378d0aa6d2e6992e90517df5914348b00cd11c584f557953965abb313d2c3022458c5de91452b8839a1fa04c23d808157515e88cc13b759551ba7b365ee9b485128586ea13eb252136a4c62f6eece96f148f03f1d5532e141b8338531083ba7ba973a7bd7b3295f027d1aaaf5d6bad4d179b9c7ac618e37bc36dd7e59e82993d5f9b2572596ed081251cccd2ba3db6f6cd84cd0a27e9c49434733a702c3796e21342cef5593ba7a8ba48e4030d9f0e4c8cb62ed54c93d3490a5ec75d275df87cbddcc8e2a03c906b8e4f50c49a6ec1c65e1b9e6d87bb49772c9a4e69262586619171999e2751f8cdd3911b1c79e2fb413055cad7909e
                    else
                      if c < 6 then
                        0x55e309eb8c75cfbd0bc971566d5440db1b735f28f5a8f4f5bc4323931700b4ea5bb64ce7cbc09641a9e6d6e6e5d0484251562984658a5c4f283e1d007899f7842c15f329e68002d6a5b6a24b24d4cb483addf2d08e67719e2bd7859e048a73555925ca38e934396bd2e9412900488830995cd571889b680d8d02335021e642eadfd3b3dc9e993c42a8d4d2fa210ac6b1ec303a6d781e7c62a4acb930846bc50b2238f11ad06f1b5ae3384383521ab160c0c74880327196cd76235cdb84de5285a610d60f60a03063a9d6a4db4c46a3aa64402b23146dbea0a5004511c08d3e30dc553b1acdc368e9fddfb227210b035cda4b5f62c94411abcb988546f2c8431ec979d426597c92f72d129b5827a6b3c616a0344ea30c38e1882d046974b86180c1e9ad96e0689aad559f306a1773006aa692d742f09b9220e8249f475306e803328148ba82c
                      else
                        0x4bca3b22a3abdc0d468058e92ba08a740ed6c351ca7a8a16d40956e993da17add959d706985933a679489910f1072efa1c48c3a00d5d6fcd73b8ce0aad7b1e17356530ecf7c208a0d17c1be7a0f69cd0af17503170e71bd0879428dea861cd29a58d8e6783e4d8391ab66c3c3afef89d7ba3b00a12269ddadce103ea22184701f228a877358cca036d78d946cb7bc74ab1f44d2562d58ade278852f938a375bf25713c494b100a9019a28962cb180dae89a07d0a6099f64704ce86f7924617ae81acb8b929590e8e6bcfaa49dd91b8c505d82f658819dc9a9e41b8bafe1fbc23735140ce2af114bb8e532c181dda82e32530185a0e96041ea40df7725351432a4066d131b815326ca6d18be7ad1b3f943b1549e5979cf4a4d9467ddaf8849de00edf19be67ab3ce585920970f18c07277849ae82092ef6d0b7973042bc04016713f2ea9b324
                else
                  if c < 3 then
                    if c < 1 then
                      0xbf9bcb597e2e625894b9921e982957523c47461c53b1868426a79ef35dd9584632d9373928ad1cb426c3d6e268ed11203487dbc45424efbb2c6e0c58a276d1e01260782d060f64485298e9e65be0e44e1da3952cbcd9e171af0abe3183e9cc9f87ae6e2e6a8dcebb3716d599dd2679a0eadde492d460c75f201e95993dee3b3a2b7742ad9322bb6869bb6c50df7e5bf3709b0e392359b92e0042830709aaa6806445745689ae777334c34c8166ab0f5d87d3c471dfcde9912e624fa9ec5e8502651057133c934832b218e887186bb91556d90a618176e364467eb26e0a0f8793e36d5a2fe2c6a38dff03561a967e8ef816e0b89b0bc374bef23f269d21bc159c9e33b6d01289f92d8a2d90ae2a3252df0682b9f56387e448702a87278d45c22a6026fcceb30e2eb79ef3a9e175ec09b5eaf69f90492b8516ecac6d171181044c727988aca96
                    else
                      if c < 2 then
                        0xc38f271ec803b9fd8a6091b4112dd076aa3c69eeaa36e39fac90291adc9dbec1969859d8edbdc7591e9a2043251f19a958d2bac781264418983b2d519cf794c788c478dd32da5141b4db36d45052a0b6d8bc8f060800171df3c97399710cae77005f1ebe2107b6a41413ce84f29bddbb18fcba69e4233c97bad39d4aef0a23313789fc9811fb0bc52de3b01c53aeeee2506b9771af2b445b6cd772bb13c29dedadbc380caca9ca1bbc9de6b861dcdf0323b86d2ce6aad4e8b42312befac871085dc6d2051a4675fab01f94df801486a5b03b2d73df437eb524e206e681ab6e1e5e912291e2784a382c6049a5ab9e48f54e3b0468791819502cb6d5d2caf3f2394947d8346541f0789e4ea267215a7f6c6109b09d9ab16d1352e1068e6446ee6835e1835ceec48c7bc4f1c107ded1a6ec94a0d90200ca8a917e9b06643814433de7d7056b88b
                      else
                        0xe19d7486553c12ab6a18820d6ef810e8722f49fafb762a171b58b8769ddf5cb1310407840d6267cba76beb871da722b19ab4f6cdf5606753b829105a8d8aafdf687bd181cd7ebb0513bb78eef864d61db294443aed4548c4deb9adac64a1c6ca88c243817cfcbc4990c19ad286ebd62d7e606e959bbb0f2f4ca6a2cc49ea763872d205f35aa7e0e745f12e4ef6a556acdae0c09c724f649151ae183c0f41365d99a81411ed5f332e9a6cad46c8660303dcd46154b81b46b88bb9550cd1277a2f9564fc8abd404a3b81eef2693112a67a721deef6a87768c347a553e6bc76969a062c8ac24a5ef4b9e4318128c286aa02a5f271010be6996972e550e3110c09deacd6c911a64a0f1149e2d98e0cabf0d670c20c76eb7f2878762c69f88d495132d5699dc4f81bc393032ee9f361b895bf6f0825be055111c5244315913c8fea785fe662a96ee
                  else
                    if c < 4 then
                      0x75a7ba864c51bf25de1c774cebcdb6a752b6893bfa78e3d76702451ca6d3540892845c4252c02990a76cbeded3913c153d5a4096cb796db32c4477f4ac4533398050f262e4616e64ee50caad3f30b0c347a4a879db7508eee3202ecab8036b0ba2f909e5222f19624e8622ce027a5b614f12c7b41f7a9bf3450ae751ba7154c9874cbb84989069b924f54727787ee2617258f24a995b36265983341df1483ba44141698ec5567763545e8ec25a04b4e16db5e7600c8c685a79ae1db215924d6b954182865658f3a534edcb6e14b988a682b0c631cfa2640a2f8787cf33846ab6f8524a729df6fa044e7b73cf0db1c3a640e4a6aa9551741c7a259ae68878eebf028332d0b0aed10d45f7672c688896b1c7c7b18755c1c1dc4606db816ce4104069e8db10329eee0c37e3554c81ea80b778299c48df6e696869e2008eecbc6206a2a4a487d44
                    else
                      if c < 5 then
                        0x5813e7a43eadac9c5936a783a875c7800bbb5e5d4db0d4c281b92f527b7aa12484a0ef0dc248a634e4641076288bc123511d1c687c70835daf8fb9d45563605f2886ca3a90b005077a0c3551bc3b9e3a5a0ef975194bb27e8eacd2a27c546a60d8a03bb30ee362703573b5d43cecbc2aa796101e7ba4392e84429851dafa8f07d5eb05551597a650fee468e9ebc0a1ac07cc95b8ccdd551dd58cb6f5f1420b26addec89410c30b4cd6e69591f6e17873778090d1a198479c0877852459a72b3b590f0cc255f154ea6950e6a3d6ccf4649c7a622e85021bd1157e2abd76d82bcc5e64ba5dbf400bcfbed97c123baf09b2d113f82c51b431dbd39aa14eebce5248823108ef030233d7352b1b3149ed08791bc2d0cf925085e5472191d1a21a70cc8134c50975a3ac5aad4239f1d2905314ed6b62ab275f6b9717a3b8600b90782108eefb0d817
                      else
                        0x919ab195cccaa22907e3188d2c5157f005997a05559e2a6133a6edc17958e62470284aca7823952a2dc82919b2e0a3a60265aaa88dd55f6edc9d34c89336853d4ceb955b50270db029f403dd5dc231c7b88b659dd932824dded0d11f0481ec6f54416a91da49c7180ade8837c8a084a121700cb76a529113375ee04e6e4e536c2389ddc97dd9d5439840cedcf50308b02d7de2ceaf266babe430411405392fdaccacaf7be8bba1e05a838b860005667b8a4da2bacf59554607ef1c0c999a636074529d8c92dbd9762c8473cbe4c1878f601c6271cc902e7250a09e7f9bb5b160afd088643901e2cd314251bcc15ea64b89aa95b377b7261c7a1a64b7168224ab91deb746240311d9e515d7b902db5cc0ae19603698a949da0184e31d41ca3f277820a77721d1a800d6ed901e9b778d9460f7195b0a228021da343679370f0a84ca85a114494
          else
            if b < 7 then
              if b < 6 then
                if c < 2 then
                  if c < 1 then
                    0x49dec3ce5d81c49cef83973bd00d23449124331cf8c8930e789a96958e9c9f9b13cda15e3a3a27b2ba8491e870449d0b6ce42b503e160b6ba29c69aedb0c8d1b30f230346287b9446ab9c8f2bdb4c2d5499650aa5340c3e40ede30b4a28dba989488c6ce608182823965d9cf229b0bce7e8e4bb14f81828228608c1b576af3b6761db42791b52614b84a1edaaa3af473aefc6879a6a7d582dc8ad06aab60ccd1ee306266f2ba2a90dab9f79a08b169e2dc1d3a7846841570ce79dcf3f7d2b8f68892a38175cf657b1c2b95649f4e965030cb6ca0f32f714c253a0fbe214a5265828845ddb53ae11f0db7443799d8d553eb4b46c18ce8886df6a1fc716ba41ec2314bc0b13c1563489c7212b4c91ee55dc6e0e25190d54be1a0d0a83d852348a5d90f099b96f446a2f3505a6480fb155df11fc44b3bc6d4d4aab842861079259016116636073
                  else
                    0x5683e48681516c456f8262039732ed030135366d417dc9f99fad4f68decf7218f8c76406b09b6e650dc768a467a24b7a15ee0e848359583ce2b2a82ed626831a9cc74ba107091add93cd6b6540eee47da9531324e984e9e26a216c4be77557c1c707dddefe701edbf2f29617d0d59432def3735a5bdcd4f4e5207994d4c4e4a758d4451eb73121bf85e98dac2352998a8421751260153a45e1b092cc20f2789444aca7c3fca4638e11907a24a2aeda446c9c3bd5ecf4534dceb3bee58f0b08803813752cdd308f54498cb7896158d82c95828eaadd9366b224330ef36973bdec59ea4e8f1755d33037434ec0ee3eb4dcc6846cd1ed356b1e4621a6428efb5231697c0f9c509dd88ad5490ed1d9a8d609bbde95cda10ca670d35664d10d5227570982719ca2125b8e9fbede6f9625542e16a3b4f6110d4728800f369514518a619ab5703403a
                else
                  if c < 3 then
                    0x4e40ed8e327119d1974493d0a874de744bec16c42ecc45b55948464d47a368072a9e66f315f50294899ae9447849444110f55a81aae77c5963067523dd6a87e6736694780301d6d1d847714ec82e454b3490af1485fbf7726c8ac3532b934cd539848441fe4b13c19f3a064fc9d25e796ac65f17dfedcbebf38d803f39d8a3b96b801e77d43a92ecb1536d4f154052aa657e0fb5fd12ca87e845ebccd64a4b17529426b672588eefe1b980426d9755e8f26c04434dc2e84d8b1dcdebeab9d1014cb6f22278dd9b74e1ee81d9516d18301d4c6b224fbd8646902821c91a4813cc8f69a33255829e97a27444765faac2dbc82db3cae9b85df10dd9227c6b333b38c387210593657ef4780615756b7278a2951987f36568efc45ba8f300f494e58c773b331aad8f9fbdb8477f07c023ae44d197b096778850730b82c710f378ab4648b26a54a9f
                  else
                    if c < 4 then
                      0x57750edb8d7818058b1ba9170b592f9d4285f1451e4160012d533a2dc0ef096b72c1135b96a47a72c983acc70b52c1b2c8fde8a8c24cbac019f27ba2503916ae4153f0cdad53bde526399f349ccc6174b914ccca32bf2c41c29f5cfa1ead7b40f01b2dad31dd49849e38c108c5fe8db5e2732322e6de2b1575a3d934dce86e9e4485c8c69e2e15962cd9272c74298023245f200799b5e79a6dc8fbf9b77c02a4adf5d22e767b07511cf37a443918b3a4902b63439d076bc476cc41b01e4e01807525217243158825c8781e83b5f0da166dac32708a955a20b00bea475038c05ded2bb667d52c64ef0d5bb42388262a94bea00e37cc48d5e6b45ef4ba3b7ea92a94034a794270cb2e5001cf8a635be70f1f3ab71e3d9e87d4d952243064c9b4613a57939d7a87b1d981ec9d1c49744032c2c3445ad4a8c2355b81e15863e4a456031764954e6
                    else
                      0xdb09f732a7cc2663e8832d7a2a63e4e443a18552d63752fc2d7992e7acaa22bbe0e74d217059b662c2463747267750bb293e935f7a89d05d2ebdcf200c967654a2755a14f4dd85d1e67b5056ee4dc4db2fdf3b814de66bb4a3b7e238585e57deaab983ea9c48e762a80abdb21b03c2bac27c60f48aea964b2b10ab83a47c08af2d63c603a6fc535cdc6d044af12efa77c6138e729a8c738e5011d6f221b40d4c44604f5919ab93c90b703a5e7d4b3cbbc39d295df345e7a6a592d542888ed1ea175aebdeae6036cca6e4ae7c85a1cfae083ca4049dcc908d65e173db5961049db3194383ab9b59c2faa6378a662871e9d85c5e331563d6ab588e16513bc13762a7eeac3ba3422dc661a50ace822f1305d4e251e2cc9bf214624ac4b1114b72d9a91bef170a0ba8359e0d60aeb602eed418013a52e2c29a2e1a3ce95b502b19b9f22f6f0d2c7
              else
                if c < 2 then
                  if c < 1 then
                    0xec7d6f4501fa630d58171737a6070d6887f01ef24105cdbc9f73cf5829b89f6480cf88c4d672f97a6bbce4fb681a8c05e992543c99975e8a08d0d47a6c6e23c1bdb5a0b674a2e249eef00ac0fb85f0aaa814150f3a1a69230410a5479232a48c649840c657f874b0acaa5663b297a27f1ee89eada5af066e5e554b9ee0327f80e48279f7548800597212455a6810a34ce47022034f28c70d636c60f70c0056d087a5045251ca56069d87539466d9bea3b8a376ca02391945ca650d5e3ce0db43204b003669966ca70b543a5207ce0eb6e94fc8d1cfe97c0af1f7e6ebccdb578a67a3aa4ad70999b0d433c1e5cea0d642401b48f0bb28b058671f6e33bf15f08c68c33efe7ac5e3e129c50fecbbc9815e9f277d1837b714db4d518a09249954ce3e04ba013b178d25f102378f1d3a08b04726dd52c0e78bf0a5a1dc45d90f6c06a73d26376cf
                  else
                    0x455e502fb6236e0114c402d52b6c36d68f532054a7c13e32752b460c40e30e10d1da12a58420b7cc50097156f96e1762d3c6cc843d3ca2ca8cf777c4da10a7ef526c252a4af219edea1f80fab18c9cb199739b41eb42d00403b109a65b2d28d3e0c40acd070d9c79c2eadce18c18ac91be42397b03c6d1652037af3a60a53201d0ab0e475acf580699f9db088b5622b4b2706cd17d7c25c114b7a8393c1ab4cc8f8674e1874bb9aa78dd80d915e2f3d7595b6324e2588627a6656642b1b39e01b04436de2277729c7626a00ac6d701a5cae48ddc51157aa6dd607776701308d982f0505ab8355b2ef38e21adcb0083c45c66aded5b4b3af09482d919bacf96dae2f848e3bb8a1baccb1a93b726fe6078bb380e17ca4c40b0a853582cda1de5bd027708b5be4ef1542a2ab139c75087cd7a9a722b331407684020e92728ca664afe561157fb
                else
                  if c < 3 then
                    0xf320ef92b57c18e7288349f57c6d420fa0320d91d89ddc503a8cf42425aa6b6bc817b4109a819409a651cac2bb2e32e69a3a89cf642219aeaf10cea921b6d19ed57cb1a95f4fa854f2bdbad28b73257273e65a4382a01955e674db28337578cf1a7163436aecb6a183581746523be9e5b137b2f022592b1cbd6d62c6861ef30f0ac08454a0153a6f28583db02e2f7c4e6da9596e1b217ea95fd2047ac849eb6b02348425f13ce8a600c7422bb824523113ce26e7d662a9262366aed4e50c3316214453e53809a8531b5f9426cc9bc8d085c0f1a2f003a9099da964ea0c5e2c65aac80d72e79c5c2712a85ef171db366ac4022a9f1b11065804068f1f0454c1d5962cd57512515bdde9c4a95429a851cef0eb874c60170a40dc9a1e3b74a38c2ea023986cb932e58b55a8603c614ad0100c24c5f690c39bf5af25237f02718211a209302ce99
                  else
                    0x6c3618a045e53470cb8e321d567d5cba03b53f2dfc304b9a8af23b25e73c0b5c91a716a9a793cebecae8d56a431b90fc27a034d113c192dd41e9834199192bad70c8191113bd16bb788cdfbf62430ef7d8d9880f6b7d5a74e0f15f308c5e9d541c7cb95959aacb85ee6865ea6848ed8f205f7e2d190535298d0b7786b779be22b68df6a4de7155c712e45cd490e924313b7a73ddb8475789ea835c3c915917c8d04e7032d9e65362b1017590d4ceaa302b1acf01ab551e34e592252a7cedcb446e0f100facfc963ac97c2dfc5b45907a2327e608d0933d94856ec028e76af121cc6920529d4c7352fce5db7668a786b079ba96b6e8d33b1c561140f5519a9e5e2a68d337173912308fabad09c265184cb142b8b88d04e141d77a8eb5d39207f65b25a5a7b2d56c0d4668664246ccedd204a37912d07e71b67c70e81b1208200d0b538301bf4
            else
              if b < 8 then
                if c < 1 then
                  0x1aec4c75982c7b7a340f24ae6c34dfe28596ee6592d7cc7761f5959afac432408ad8a4a8708e38989e3624de17def1061597100711b89a3ccd5321973eba8aab4dba5e485904964b29248ea44944ef625f50d4dec4e3514196228834084d0070e0457122a12927677bbc3d1491cf27b856806c5a349eada0019bdba7ba423b07dd258d7ab66e1a612c1f360dcb1252f5bca7e55f78b4c2cdf7d09dfa6fb53a7a1db556800b692ba0cd1a1fa31ac2af112c90f4695a8296aac9340e35bcde60a4700418dd180854c4b5f2bd1145370cef1007173d48273b49e49212a81447b33b0f9d121328d431db71c2c0e5f3c32ddf03ce9b722b2d62670e344bed37558217b4dc337602ca4393a0fa6e6f36dae8849a375a198d4b996bbb1e9aa49e81fad151b1c129c57c7f74276264257c035bbd582103ccd3c2b87a4d084cd53710043a9036465b130
                else
                  if c < 2 then
                    0xcf46826296fa09ac27599b622d5853adc379df23fc02dd04d68ef37b8735818e238e95a1130a1b7ea1740ceb31e645566f4050253de250d7b2ef59b6297497c8501429a477e5f5200ba038400c7c246ec9946194eaf9187e2ee06f72cc628756f3a4e1906478d747ac7d384e20c3e3e7bd02d51bc7193a91c60e6a96b714598920d7b176dd0509808c5a78938e65793c1ab87771e293487be47e40e586d5880eac736ea13a242db8855554944e65c7733cafa26b821f137cc3efb952c84b636081725e50051ece63568703e1094465209e20e70c8d4557715552b1b52efb65e2d63e6ac254b9476ec0cc5e44f091b61534f2c5bd0493bdf0254dccb03173eb426ead199eeaeb4551d307c6c471c86caeb4d700bc9864d3742f28b6019553867a425b799c17f006c007423836d64ee7f2d9c39f095f4f51951fa74a9356883104bb75caa822f
                  else
                    0xa0085dc1506ed30cd3edcc8ab9c44f93616320b4979142d668e332682b5380ce5ccb74044c09caf39c9071b917d6f6e0755af401c88474049bf1b3205bcf1f4309a248facaba4d1d390f27a8dc00ea65ec4b831711c740bdb956933d0cb5fc45c95f291369ddbea6515e7a0bb3965d8e2bb301edd7c59a3c3d365778813ab0e1c320c4a8e9ce331a9ca880b0966f59074b20f28ee29280a370a48e2c95d3004501c2066afab2b60fc138bb3f93306f989b75f8e488a0b754e601b8358d6520643313a0202bbb30279700b942d80e167e4dd3dcd97418d6fcc27c7708298b5dd8bcaab473b0ee175ac5682f7a81302a4dcf722822ea0e60d40264d89395c71ad4b487eb66b127b5b6506bfae0cb9a1529bc824c44c5b1c1a87d114df7d842bb6fb595ef07772e2432822f699d8bc93aa1185497852d5326aa74e2c008e548804775b8074c852
              else
                if b < 9 then
                  if c < 1 then
                    0xbea578348807a8fad460ff1e4c40bb9a0eaf885d2da8e044065044304059a86acf5bb5773d2e0fe95057e13b07bf70098da69b694b5c7b446a8d98626799224c89dcc7adfc6a2b53ea882f7c9ad361407206fa94d654ebb61caa7cba81bc639b886cb4c0e95d7d9305626d92a8ca11dc4d515e52a2b6039ee2c5ee10406e522338015e85349a9cbc05674055528fcbdd4e57af9dcd037bc6310b1e9b82086e2622e24f4439070ba2c3a5870af9e98b1af36697e7dc61e12a6b8898824ba981273a8a81bc94632a084eae31bcd600c4434eb201860fc4137598752c6367726f936e4ccae31d7ada5ba854b55a3c3399d2ed68971a6a9c86626b2702f9f2be907aa2ae91c394783ceaa62e82b17af0b14dc994a2e90ce12f5f935d51ebfa62c7839a8083f1dbb32dfc58bea02498006d8180fc15b585597eb573cc8d2d470d041d1034b3a6c27
                  else
                    0xe0c55fa1de2a0c69908b26a43e045e89b33c85e169aed1664b932592ce7145941241e053c113a2db43ca797cd2403bf134616500cf29926a0d3b8291c2beeeb9201ded931ab101c9783eca41217367b92f888ec2cc9eeb51f742a67c87d4af050092e3de409391c1cb8c61aa79a6d94b7a6784b6dc0595f71f545284b89939fa054e552e9f973ba195f240d116d62767d1de9ca92283be6c3cae4cf16380ce6f06e5b445c8004529c189b36ee2ee308cc80a260b258155b50d20dd4ab968666c8d14317b42b902c9e4923e8ae36d58a5c02acc33950771006293784d0da777b30232d6f90cbd089673b404bdef740ef943b3b905958b079ed57f55fba68ded6cd2b51264f57341b18a4d2d4c5da3a663d3061076ca66013685d877497abf40e27c1702a305c849c4c0349bd65813e864c5e9dc271b40670c2dd78765b145111e921826bb61a
                else
                  0x29910cbd5e5a3655207698d6746acfd317b541bb6208f3788761b17cf47a4d47e6db4b568ef45d32e710c0846c2a96da103aa9238342f2fb6912b82568b34c690a93200a0f2ace416b978731871b9f52ae6de0e4d2c8accc796b02bbc3e1fceb7d5a2c1edee68fcaf1a2fb0c53b91b814381b5678285a98980d5321743ec5fa456df1d3311c190ac2254ae452ebd58428fc01bb61d98a75ab83162155f8a9f032eeed2adf210be0f4b6e6dd0206ad417ad85da8acca5c13fb040e82815af9412e06a62090210c65911509edb59b9878df88aaa825fdb062551964927c9f6496e2f8e34ac43684eb1d28ef12ab47c848ff153c77881086b7ea39ddc9a49ab7c99b0ec80b75b5dbdb15c3744bc26ecb0addfa9507ce5e4a8356a119bbb4b7cde4f4b1928647e40e8ce86939eb46882dca29c068d7e7a6a16debad2baa1a8cbc6193094222d12d
      else
        if a < 19 then
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x4906ae7eed10aa62b4931dd8ec83a374cdcfd6db177d8c0137148cdb59b7c7081c1a61de09f1cf57719b7fa1dfe0b5ee2e99d3e3163a9f9d0b9fa70c01552d1e15aecda3903827941a82a08aa7a38746fc1921621f1ae181a7d5c7c47ab698e288a9e3ddf2000f303a3938c87fcba8859c68de55db155b23d75c94e42a4a49a061a1cad90dba37c074e643741c95a1d628a42a2c78619ce34fc724c4838e4d7d56ce429f10ecdb0a993c74e2399a9a361d0d823767778f3f60fb7d9284f1c7b15ad85aaa0da7a19ecadfb5d16914e3cf2d94cf1bb72ce52304db8cd03c0c6439f0d8de4c0a4469411199221e6e7618d15d3504b91daa7eea7a378c4b0487d3b366445d94f51eb890d4a7181e56c3b334388273e368bad87db0baac10b514dcc223ae47356a7175c3487d83c4e2c5bc6a548502e03bf23c460f94635cb2522daacdc8f3ba079
                    else
                      0xc8ede28d968a043d90271ea36b6111297098822a5922568c759bbb31f137909cbb840dee23a78623de52e48aa138e02ee60ec0729766856c4405d14b75edf7d47ae6b809fc4d4f49983e4b5b357681ca03f3a2a65d4f063c083b48b94d5d5d9d16e92bf7d731f753150b2cfab766a472b24b0a8ab9f0399600275bc20b7baa800bdc264871644e634c4700a0f929b5fe4d9231d0ad71f97bb5595607c01e8260bce7712eecd26110a3bef4797b45ca8d5ce27b49f1a44250790e6b2ea1d20541ace195423bab93ad6013bb751ea9f55cf0be52ce9847e99cd61e2e853a6d3cf13cda75848f1540fb666e95cdb5c7c3a03c2d06df87c930aac64de514671ccb46c2d21cb95c8d0616e63656363ef2e6d10132807762029cfa6d7d03a47d16dd9c126de628a73cee041865bc4399d8b704d080881e9a848d328449939be4e2fb7f7e632a9464
                  else
                    if c < 3 then
                      0xd15bb64aab5b05227b53aaf2d61064f20e8fcc94733e71f4e1a305cda882d1502fa48a516e4d55bcd0849987066665d5ecb22ea090c94a8f21e6116ae9678a7086f6170bce5d030f52829fc7c9c75b155f3c9756a01e17d04bedb0f5e3857052d2f5b260dc1e6bb76e6f66b1b0c7d927667b4564482e256a0f56f5733ef543520d4c6b43a65531edf62f8a2409c8615bb9305ab9cc17d8a6e830d442dc33c3bad2b81e058dcf4855dcb8e7a646652734b2d896b281c6cc82cc31b2dea44e8a8b8f12ad121954372783dfc34ced132950f4488ce00c9ba37990df080c235dd641a62fc9f752cdcb0679f35258f101fb208251e792e6a56dc31061d51db38762109d16e89a9cb120f66a0131a684e70cd501b119a76dc38703c5524c4442e685e6befab00fcdb891883ced920ea930f5d0e141e9c17738f3cfdb3a1f7dce0d0af68c13c0f20ad
                    else
                      0xc4dedabd8483d19a34aa1dc7cea441435bf097ce8d1cd69b4073ed0a302187639a52b51a1adea82143f2a44cdc2d24f5dec0475acf3a3e9ad632a24ec26032aa52e726ecc97e8ce15c116d6409361c4ca54a56d3493d8ddf26e7b38e701a4c1d5b32028e8063ebc5d1143a2a1940d3d5d90a8e2dd5291f3a1cca5f799128dd71cca4d22e94471b9d245d9a75110df7d605dc06b592ce00797830143354b878935c629a13c665eedec53829750900ccfbf02ae4e52fabaf0d90e809669362fba3838e5939dd312aa32c9a82ed6a2ed28f242e98aef1999740e4f3c8e8d05e588512d76b44b896179e97693197142884a3b82ca6995c8742a0abe33cb1b8d6052418156ab7eeb10228c4eee9a70730daa80abec6d7e2d362a94f34334de321a0cbbeeb1c5dc3d625475bda88443c3a24a5ed39456a20e8d9565dd991f1b9930bad46e883aeb5a
                else
                  if c < 6 then
                    if c < 5 then
                      0xba62bb81047b0db45b749d2b6f71a8d7c3b99d03ab3468020a301e85217031bcd5bec4cb0c2c9b64f71f26e40589d578ec2dc15f18f085ef0b64d9d938f9930178c882bbf1ab3d7b207db29e8bf1b1b91f040c9a286311b288b964eb581694ba575e60df2695cc28cf05c912e695cb4242130657038476342541882a59d570c98fee410fef8aa110db2ec5b762193ad3ce736dbb4246f0596878b31586d578df0a05931d052b412eecc49912d2d16c38ed4b465adb005f490834919beb099706522352bb4a4a6b9eb31c88e2d31f10dcb8341ca05106a0fcdc89f238b4c5ef903604a74d1dab277a33d003788ac3c630e34cb00f26a464f7e63ef0ceaf1ac3bb2a6b7c7df90cf1cd1573ba4573f6aab191be01779ae24d192962bf51d42715847d764cf34d864a3e723a51fc140e7a0a106ae85ec568cc986f0e86ae80842403da02430b470
                    else
                      0x71ea5de3520d16b53b602f20ba6f25a874a0a51d4fcd8a351d65e940461b7efaed8d54d8e5d35a38e09457945b0f5b03a30968ed67ef509304e55c8bacf9b1dced719a0c0941944a951b8994208f154338e648039c7cd4c27cba4b422a170934c84b047268e02c9b24290480aa78092e7e0f6f85116c281db040c30b5596d0116ac6915a300061e28b5ae5c5ce3a71469a3ed48f2d18afa5dd3696efee01e342bab0f00741734b043664dec99db1db4d443a4a160df28ad68588702f226ca1f099284d92d9a242b87309b9864f60edde14352a99df2ae3c420d14112d5b6de4ea15a48b9df0c1a9fa0da3b42b7c818bc1691b266f8b22a0d1e193c640424ddce4a82f03d807f15502307b3629d81d9d4761ab575cfa8c93e62247abcbb003296433583d3740dc31d4beef937595408c81b96102f20551d8c355e901415d3b1605650092e046
                  else
                    if c < 7 then
                      0x966e3570bf2467281e4734258cd3c2bc9bb76e29f1d707b2539f3d9d1086fbd44c79bb5b7099f45926cd2729094c139635cb74a5086a43e5c6391937d3d0543c1628df8c42fa20e0620e99c2310e3090d2581b8503811d9671e8594d4d2b59a945af951d59496c8014a10f8bb24077a1a1d74b51ba7bc223c03c03b8c909a588a628dd70b4f13601ac007aaef7c328fcdee42840ae28acd9d5ec0af096af8a4f1e5c8ba508ee1a77573a948c5d78ba29b0781ee39e46e520bcf6e160c02248d2775b5b1a6f5bf4801b3abe499792a79ad80247d6569e777a18d0508a46240739a7b36b75948a5aeb627851f1349a49881a4362dbd7a67b39498e2d815fa07f0b5843a1c303381b35550b856e6c1548dd2b57a32250e87ab0c266c6a5b6e27389072ea98c3a754b8270f7446ae58c04d6db960d3d71c26790b103bd57957a9a499e87ec794e
                    else
                      if c < 8 then
                        0xdb5b96bb83c5ce397c792659dc3f082c1c003402324e0250701b4c9b5ecb1e46264e0c965f655a1509cd992bb07c9b364f1da9a8b279ae31232197d4df33da4f013286d532a83e0f302d6d7c7a11883643f35e79b8bec59698b6ef0eef7e128d4c36a2144aafc4a4e48924de5c548893b38b9e9627a9b94317bdb31d0c310a50c24a40c1ddfd51caabe2110483422e852e419966c026328892b02a82279bdc8b8586502235ea5af8bc9bd3cf5d20caca913fbb8d338b5245fb679ed8e3ac764b195a8f107f2f4a1b650725f8ccf54cc59edb15de45b8f34752d760f06ebac8534519470d248da3cbad9d510d19e4a2de00cd5a5cfc5f2dcd16e8c1eb529967a10bc5a323f7e01dcd50adb65d49e360cccff278597b1035bf985a3868de04a1524885c5af4b2d65a71258ec5e14bd460cc834b2c6945dd37c68826b8e84c72716a03e3bb3ec3
                      else
                        0xeb2e31e3c2f1523a7309653959393332f8c569c59319d0f0438d39d80ea3233917f3736c15e309817a2bcb652b1c1a4100cbad57c088b5720ed7b2434143f43a729c2ee6a3d0308e5e5dcfd48ab2c0047ac99f27a283aae645d7b5037532e8c493873889f42f44213a3f5aba605a6215aca1572bd55298dbb5f6f868f254a2a64daf4763db48176ac2ab3396d172bdefc1dd2dea909a7b280da2ebf8d85d9f119d2b187651c3a015ed992440d2bc249959e4ac5dc45a5dd0966bc443d9492ad56153a7391cf64b50bae9e59ca8b5507b28a58cb3723884757e76a957c4b4872a6dc09ad9d2e9ab0b348153511b6e1ce99aecfa83a8a86a688c1570ed64ed070eb1cd93b792025339c81dc48c160c80c097086e66dd00e1e5469331c9b2c5614506c90c9e78c1202c9f1870e2e879e17d13d28470092b872232a7f2b330f92f8f2250123c1ea
              else
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xbce73b20417baf4c4ae47d5d1b79bc2c1a06748ece3c8a73b8e2d459b35be8dbec867be1a1de012c96594b8b8d27545676470553beb6b0a576a978e70894976bc95a4273077714f3cfccd55fc08cdbc7ae57b6e712bbcccb651a41cf06db3f3c3021375b782988515172a2ed950812b36e22c39a92e25b98b796c0d629c46df403d252199084e7f0fdc57dfb3cb6b5d71c5620d657ca6792fc59ead070b78ceb0887e8948f09b0e422c8b99e150b349efa74a0cfa9116b5e2107606e4d38dcf069e2baddeea54506da005650a5874879b0ba06be07c314640257779d2ba7c284d8558066e25a06dd4950a5b4e4c149800e77e98157e14d6e4ca56ef12e90b11020412edb4e9dcac10fc349c624d6ba160a84220844300249485640c22985434a6e2a553633f4d968cbdca8a8b5626918ca2f652243bc1cdac3b66e0dabdbc67913906a98ba3
                    else
                      0x1ab411722d51dca6d53d7ed9158a244c26b09067161898a4c4fc44218d066b6bc7eb45253cae3a5926313d1d431f0cf2e8e79679a90c9cebcbb91e15e87a5df052cca94c0e6b03213fa8c56cc78171838c1ca31b403d99d76c9482d4713218e75c5cefe5cd436f9387a4da2636b7fb1525e99dc59a2626a5a9e4a154571b14768ac98e5c4f7deab4eb73a4d6a88625d9007b4497931fc259226fba4ce2fcb0e02c71d843a69075e555119fcf5b1bbf8178173ec92370e12c9e4585a224e9abe5ec2555ded2a02124a8ecc2ad5830324c1327b75d6a71a6d22427c9ac836959220d082407cc723494c4184fbf02a741b9f1e8ee335d54f1808044ade2036a5c310dc990252fd0c67965d27b2ba140ec589c1d0e331ddaf698e5239d7c5b701a4b54f0ca1ac11b2d67d77ec1db134c9515397a1484c1209a9396c52e6c1600b3a558c706ea064
                  else
                    if c < 3 then
                      0x51bed7a5ac86f11ea894f01769d807b7a10670b881d79c24f3892d4ea06443b303f0a5b5bd4d6e3c6868bbcdce5b74bc6426a07b49faab9d7a3f50ab344153c8109678ca933243b67792ea0b926d36cd20b3bb9ede65085d71ab15acf696b50ebf98e9b72e363bacf5e870f5cbb7230b51598a22d88e20ba1ad263f2651ea081b5b36b1162973a88ae4a4888c19f9822dd03413422a399e8e5bf8578a51b188c23146ea54e68e8dacbb05e5b43d42b073369395e9c2ec4c79514b25d32f15eb6ae48e4e5b0815384684b9b2fdd5a436e9c6aa5e39b15560fe6840e45e4a348fef5c4d6cb7f7de702430c3e9ca98a8c98725132dd6b822c15a950d98ba0e8c974849d02c5dd72197347a82959dc2d3652b373bd450cd4e30748cee5d4ae9cbaaa8f67ae1ab4549b798474042a39f873f37bbcd6b8de4996430f3c135a135ee99c4707204430e
                    else
                      0x2b929a5665ae912297c6c6ceaabd6163574ec56f115112d5f212667ed305290657cc13612c188f1338ef59f0c04429114e9b855589d857519eb1492c178f3ae28c4701055bb46cdaceb63826dbb6499ba49f89cae93796c463ae867c1fa2ff03015e48e660e6ef33ee4106bab07a44122570a043cf7ee403731ef03b626139ba1b0135c18a133bcbc3600e9d47a2b518606a52d14032a1945fe716e2a324ca6596547898e03796b425fa5a823b1e288a6ede3601444ce119101bdcf5425187af43c2d89dd7ecf3b6fc8f39eb9ad06fce3acd1cd803255c9e35e31d9582f3630d45a2e7b4a504ac61ae0b834015e882907f677c9f980d295acef3ca29415a14eb069a8f713a505b442f22344f1e964ad45a7507bc8b6185acee1d1b501e87695a70df1703b33ad12cf31ab875cae6a912b275df180b162d5468971b7557d88484746518078dc
                else
                  if c < 6 then
                    if c < 5 then
                      0xbc3bad4b5b9c52e69b95d02278fb3b4e7b1abf59b3729d373012fb36d10a1c5c454037a7e9a449d4912b3142cc88e6db856ae500dd8be5b4adc37a422d6e61e0adf63efc81730a273173ac3b38ef175411c29c031e474cecf72081021518ae8fb17c30c2b8262f4abc6cbaa7d3101dc9595f2053187b74b28cf4babb235d9f14d1e228d4797d8dd840aa9384647cbe95b3c94c734d19642031440dc432a474e78e5b5bbb5ae068e9cd80288545bc66691a7f1edfa923a1d71c01aee56010a0210bce62b86700a8b022a9eb55570875782633a78118bed5bce8403674810e5adb24e297cfcf3a0d380859a2254a448765a0b8c6b098f72cf0abe02ea74f16b7a28172b63b2d3504c9ddb8adb82c46f1b31439aad72cbd8ac0ef1b4dde274b736fe298cad557f9e5595e6c8b56e276fbab4113bea8e86f6ac1099b66c1a0b11df63152ea54208
                    else
                      0x764e052c7cbab6375d70d57693b96f93caae053f0b5224d0483e07e1c004bd8ba98b58a7d289341bb0bb8e2a0054a34c7d281dcc09f7d38ed48f9c470563f80d262be300d18925c4d89ab9e14de1d2b2980f638a937f225d68aeb23c1970f1914522a41de8dc0b314bd91bb97dd7386c9c794d60bb0ac63abf2d3a63b80e348619d477b36682d056644938766b899e1965edc1684d947c6321d66eb9927b54a74544b7c46ec8e48ee11ee4e1a100e0f397ed35718d7c37b4032f69cc251258dc07917a2b0a32a17a19e0ead3db6cf1c707963d14b5426d0a7c7d20e47d693326a5d9c097b0538c0c7832a5cbc482631b300e465b87a9a308b9b1814e351c9f05cc8f8f0b39e2878e5e634f7b66dda89101013ee0851b41d749f3cd07442031636426288cb4f84afc043160b642264df338368f600342061385b0f9a8ae08caf3d681004f142
                  else
                    if c < 7 then
                      0x4076a55a9b9d3d385cbe7a8ce63bf0898b20353773667cee4917a2053233d356d148bbb54971917fa4a55d1bd931823c89b3ce021831381c9bd594ca2b4112c24ad79b70d4dbac7191450f41761c8d6dc0521d962f03ace863d437a0eca59a816500d5ac39171e3b8346f6ce45a704878ec6a41675d6c68d9838000934d1a816078573f98a58d0a9502ed740127e0d0fa8b8e4de678ac94b052f31238675886610afaf92db0797d3e9c00eb6e573d97a15a5ec28b0c37423a607288ab0a204a79c27614145442788aba52e198047a1c9b2e7ebac1c1f425a48917804030095494e04ab8054b3c809bedaaf12b47e08431b6c74b6c312e3c04b61d78297304354149ad95d2c08c0e4a31ad44fbe66ce212919de0d577eb0cf1c15d81820a9f75106379e9cca3cc5fef41e8b5388166cecc30d71aca6cf6d1de8e316a6152beb5f263d8b4a45b
                    else
                      0x9f801a78e61eb0799162da1bcb7b5ff0d873910231071e6ae5e618b278cbd82cba88476b12fbd7c22b29d1e4c7f1bc8c9c3b8c044346bce36e3de0e01ed3da6df3567675b7596da26d1ec6c4b509db6586dca8025334ac9dfa202b34e3528bc4062197e0e5ad4b47e1bb903c1ae32fa6cc3bb8520b3b45a813ba61552845a8095a2c84117c3b3acf889c9df9d9c4e73c5fceea4b4ca6572c8d8d7deead9eaac4061a84e9b6e9cba6094be1d56a518322e6142daa6aca90257916044aee4e945c8a42f8b1be2ff0f0c31411d71ce2725d3565924a8ba151850016a918c8336054e8b0d3c30c2d8ebe77c9a8c45e7d5cf9c9ec40d78da25b4a3936734501d1c179ef1199680ada8a15e50e1f4bbe5bdf9d37bcb433c4705138a247f22b955a5a579ade668907e639eb5441902f89368cdf9708ba708f6ea0987c614c943350bf9b5521697a925
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x8726486caaa46745758a7ce8eabdd83c7e05d8f5329424d333c8b265bcaab97e8e97b388b58ce8cdc425215afb48552e253673c5109016be7624bda255e0c1a238dc2e4d3aa6f20fad20d0a7004a694ac6486d8809602c322aa0e23516701d050657323cf857bd54ae9aa6dd6965cb283767bf993bdd34b52665b98e0830d79787d2f6d331342f582d8cbc59071a5da481993b7f4006d1a4a65886403cd0f9d648e12b011a0d2617b9b1a139555a495a548c50b7b9525796eb986a6925cc4a5c3dba07ddb30b3239072c7d5dd6799ac54a518c4d652857bab8c78b94202758aa390d19d2f1717797033a0491cb9b57977050ef82acb70a957be916e578511586e4c5379ba8a7109095bd05d915187f157c89a36179f0330d3454a05525b0ea4a8095098db7d780ee87bce16d21370ac58cca425ea41b9f370845db5041db15560986f110c06
                  else
                    if c < 2 then
                      0x9304d010aa5470ead4365ed83bb3313ac2c974c05b705413374c23b2419bbba80467637aa8939c853dd35bc8ae4f71014f49aad786e97d2c904135a8cb82bbca1a248ac5bcab7bf6b33f0bdd49f69a74dfc588961cf60e60bcb0e62d80427bd8be897b70cd712b6d058f771be588cb5098db03a9e4971b3aef30dbf00cad02d53949220fe9d1b59045ed00bba1a96e6c0b7df096b10e5e03a47061b2e160a1631b96432256d5f09f6dd5437a6e9e613edc0e9aef3bc832a701b50442e671261b674f2b162691f2688fd30aa6d2a0b51c6c184b1907690b8480be8eaaadafeadf1ea61d52052099befc0d0685f04d54e9d5e631d9e8d871f8dd09708b598ac2878a39ccbcd32f3e0ca149a0f246196971203075e611e8cf912cc8aebd85dab5b96b1dd588b82f9dec9fb2cd6d39f3025f648a69edc46bc492a41c1aa423a98b613b917d86294
                    else
                      0x14604b51f5f407aa180a5ed1b0acc0c9ad223a37182546a1b92f0b2072d01033a5be47269ab5d59d09358cab2886db9dc90a51d9c66aaf0446c244281578de38b6667a27328fcb29f05230eda060da8293e2fa385f655db465523545b3ea9517f1735f3fa8930e72c3dc8b0bd5a9b58c809c89d1ce78838c4ac3833911da3e10220235b25b46ef1eb058677598ee6d0c1f622ee423ac683a0327ab9a542e9b73c38fc21487dc7c744ab9532e4b40c0711e6885a836da52a3552452a985e97d9c06278c3cb84291cca04ea8c58f02de8a707b4b1ce61cb55562de2f6c569dae8335257710b0ec9c108517e687b125891e15b7d16e0eeb2ce8837a3604e3b20b6b58a827049dd1f36585e41bb49c36343185094052de0b0a2ece3b1d2d1159f7d09d707979d18f62592e25899d6e70dea8d5751adbfcb1f5dc04daa40b589479b865832b5ef06
                else
                  if c < 5 then
                    if c < 4 then
                      0x62c537146e17bf96d5bbbcb730ca5e60be4c53821da09d4a78253b5e3f13b0e0916b510637022a07ae365684607e5287e5f7c3ec9d03c0730f0d4547e2badfc1b438d03ebc9ab3667897cdb335263b0b3ad3b979257b81998312aa95b9c6e8dd1106c7d10d4c34967293a18e262a4299f583343623d475195bb54c32d1e24d61504e3210e0cb5a45628e71c7c52fadb9c990373d4b5a0d1ae8dc899cd50d723e68e07769230469a50143a2e37f0e8db7770f7eb8b92e3c55d543047f05c0a83cb2e92b027cdf93b544d0bf3856c7b491bb0cd616a15458a8efb22e89d5bab9d7e2bce46170c221687909b49a55d27d89d6c5d49d73248a8e3162b1fccfc8d3057b85d2add6a378601c097c8a7137e1c72b96188854014d9e360298f2d1e21736f3c6ee0f5080e19a496e164710e6c81365ea8f0827d518da5ec6068edac36f53f3007782e02
                    else
                      0x1e1b04163eda827a63dbc123d6110e7b490566038c20fe51e122b0a35847d0240eb727a2d4f6dfc8942e1a92970a515f330628de12e5304267e0c9b16c1442139897bb500e7ef4acb96bac11410a97272cef0b2a7d5acb92df1f74cca02aa4cec0ef23e18080e92625a1e5283b6c8610c240669ac5b8c45e7ed881ae62d10e34400f181220301290d637b1b03146d23815477271412103754a5e38bcace8f75b946d7f64cbb44ef937ca1f366c84d7915c46bbc3444ec8af0851864759132d9f2f7b54308afbc45bf832d14ca17a96ca70ca6c2c935a1e633ae6c08dc01d2f229e8f0a8dc68006b72c473820468d2e1a0d6c6e90aa371859c141bebc2cb927b50ce408b8959e9da2f35c449695e3b9131ec8f2b4361285d478a1e320890eec9dd313247b094f1c3375025703ddfd6138254164bdddc45e525990d9ce05dfb45c25e0e6cab6a
                  else
                    if c < 6 then
                      0x9046b8c0b420382e92deab4502703a58a221b739c6af8a5f2551eea147ef8c5465afc5209fa8ec3e36a401c4c16e14cc96e3c79aa51adafd83579c741ef8e3d11513a71e19cc2cf19b140ebc034ea4bb41da502cc56cf2879e0c9907cf4b945b57981f6b6c1c27c935e4110a214d10926b86d50cf01bb65c678843a0341b7b5461a0548984ea26410ded277ecad9738eb989573b5b1d928801d50054c1ab729ce8875dcaeebd1aa87e14d733c4302d8844b51d8dab593cb6d7ae693949f15a627f7aeaa19a320dff05ef63373320271ebf039abeb08d9393cc6f339826931674a2c9b39a3faca56b482a25fae0b542efa63848a1c02af01e41f1e065810c977eacb99d0aaf9d9bdb73a05143b7e1bd20f86ee1b0edeaf44704979f6b4064cbd6f040722f81b8318e30bbce79e68ac5e001e94e6c18533a169302312b20ab8e4b235589b57df
                    else
                      0x5efcef30a530c3c4d27df51539587615fd9cc1d5d6b72b1d4b1043efb2baad52a6b007b838d4fb3142aea8dbbb449812c63d68d9431825f1ad45e06da8503bb499a718a3169036cf624abcb4b608cc6d6527709a1d806dbb74024c8cf5c3384790035d6582f63550d69d2efc145ca25170745b8366629ac714a9a34230ce0ce6a6d4e948179ea28a5b57451ad138171ce0273b2e90f78cb4ee80d25c8f460c7ba4619240f37c9642e2ddd65f62365d93accc16b104ba598e1ab1e28369f061e28a0c8595140c9a09b79e4bc87a5c42e1c223d5352e182bb22d705fe66db1a808dfee0ecadf758dd59bd8833897f15162a52c0e260b3223a65ea9484265d7340b83a6b6e1783c445043cd6e25b4fb8166fb2288123caad2a9615b67552759687325526c0a084648e229364772f30bf2ed4dd2bcb1702867193306c301a01a854c8bee6e3c2ad
              else
                if c < 3 then
                  if c < 1 then
                    0xbb9a0bc9276cd0da873da86941c2e27e23559b48f31336875da3497f3b934d58ae16954cc35c17cabb542aed6ca344ca488d1dae2cde6e45f75b4667dda657290a8da434c0344706bf548a2a88666f781a8d8e9c5379ef70d8cd9e6004601953f366217aed1fcf105b894c97c95c699844048d8df96ba22f619f0499d81a8c5f1637a728a1edef36d9ef0f6e1ddf188c53bd4d0e7c965a7c919488775d8e0384baeb0b11347df7b1d4cb2ebd06fc2d0d9735f953b55ccd0ce467892af37c77f0f06c8865725d8cbde6b78bd762432d64d1aa9ca0758de42ba353f94a96b4aaedd28c2eb3655c25198ea12c012947792d626c3c1d8357077714ad04c18380079f7e6dc02af376ce1c0b210de544c6ce93f8e44ca68b9141b83c961db0d0d722e9504b704107f6bd29e315c9228fc137222f3c21454339c168845ec5c32b27df486bb0ec7ae42
                  else
                    if c < 2 then
                      0x81a61a264b65db77e8bb9d5a5df08dca7b3cdcbe06160b9790024bdc88f1af990148159f90a7ad6bc9006c2691ea37a3c35042e80d6515d504b79f001c94b0d8fa6778359f30b9d7e333c431c0b726a2035b6439b9d4af0e33139caac0d9352d4b0e3288c530f093d7593991414eedd332424e65ee58cf20a61ee65f4df9d340370586d6893f2a357e8d462bb77dfc16c494dead20541c27a6c40e0ea8fef8589602a384c7cdc6420a42f182d89f5b46b7ce1ecbde3e9f403a9e80170056186206ceaa790c31c17ab62cf3e87ce0edd16a1c940bbc014eb815fb90e6170595a7c49a3d39907c8dc1cd2a600bd2bb2989b46bbc80f15c747c13ba04a9677e5d7c99a2892e95989debbe89d338bd6b5dacaed583cdc7126deaa68b22c8a2408190bd873cc720ce5b61dfb04ccc0edb851e41c5e36896e31d37a3598501b72f4b4f0fde8369520
                    else
                      0xb5428b824163a7b6c7152d99b004d362eb7473b91407a09c6538020af421766aea56be88a9e6016db5a1bd7090a44c312b5c58dd8cedf2f8e3898bad2db32aa83d7598e916d3ab1048b38f75c2cf40a92b516e16d2391f97a9a68024f740eba0d90c635134783c171ae88450b7ad448a16ba449b808b4e289b7b7c6382d5b8e38f525ccee8893be4d1a7525be0d304065784877401b98ae271a5c861d56de7af64d34231d8e6dd8102080f54ee065140d1e773e47082d6e6c01fb885d01dfe59186dd22c41a2f11dd59321e107c52a6c6ee62c0c1e3a21a0c67c94d2a6aa7df982b10f0e253c5820ead14e74bb3614da5e293530e1845933b891d9588dc38c47600e0893a6e313dfce59b99e49ab4efa036ece5ab8342338d012915c5716fc14e9ba7868bf2dc802596f2bceb5ee2a2c7c8277751f55dac7af2d82b0f97c492234b2ee9ef3b
                else
                  if c < 4 then
                    0x6e1d12ec910fecc58b6c21adc622a50c9f0406fafa952830780af4ba4532a40da908091e9bc4a388385f92cdec2ec6a928ebb5cfc34711b5d362c1f770237b9bac9725dab8c8b082290294013c1e227bee69f1b4d02b6e418bc341e89b2a15ecd97b2af0472099542463bc3a687cad44751cb5a0dcaf29db5c4139f032a4b633ce1ede035b9962e424c74581662cb5216b6997b71110630d268db629727730c71e69a4ce3c48bab72491296c3193f0bd845d9d22dc3c1b5e5ab0d7cb61868806d80b80ebbd507dd30b5c5cc471cf338ca54e8edef0f146688748f45259791d9a45ef3924ac0b909a204a1b2c4b172453c85d5c8474947d0e41c1f9b266e5bae0a4ae419463b303e41468132af0dfada55f94490b133cdc85985ba6421f3454fc58b85bbc159306b4c6e532e54fc0714c6b00cd4a00304de9e3559feb112dc0747bba73a1eca
                  else
                    if c < 5 then
                      0xd8244480f6516a3cba303050e3b6ef2bbd0b5031f226895de65cb20390aa8f1cd335854865d4ea8f627cee7090b2ee570664a0b9a69eb87608cb2e90695a477345f1db340c9a894bc12ec18227e15c389b558d828e34b5c530a391c39b6b77847c0c87056cc9804f0fc939aa0f3d8a3af8ca6e32b178009d69d6a65d2539a62933789bfac0c6913da4c362dcfab37c2a4a41592634f1ae250f3094b9a7139e7b426880841c76f7a52c8da88ef8b74657d40c536e9b25e2cc10986017d05105183e42225f58ba10838cae6e68a699cdaa3b4f66bce101cd9c2fbedd31bd052195abd58a531e7d855e8285863a264a8443dd030347100b2989322059791423955a08cc5b1b045e988982838adf1d4c64e51a9057e3dc7095996d88db762e17bdafa216c3a8f102037b6e3e41db21f53a2e9d89738160a61aae81f85039444057cbfbdf228aa14
                    else
                      0x7597963ece4059fc735f8b0d24274348c51fae56c2d097396ceb67cb75cb8b1e29cd620eb9e1eb2b4a12e17475bea238b6c8a9357ad381d1654e7e7079c71e02ca3a7db95f48800ad27980908ea6ad1bdbdc09e87510edde7d8ce24b9f2d897628026faa96430db5852827ee61354b7126fc21a1f078c9474efc49a2dda92bc0a48096c55c5667e59653ac0cef28019cef06295caf2b26e23a4c18798e434f0c1b55d9a949afadbb253c0d7bb046cd804ad589da3e9cb4cea500e85efae0daa822d74d326c075184928a335d015a4e486856a685a80f71f15ac074a3c8f871518f9c3dafd0deb00355e21a01f29e07f3d8f0e075dcbbd24cf02f4049457eeadef76725d9c50738f21ebc181059eb38b3b6aaea221f8520d71ef5b3c149c6ca2c77765e8355330357e38a22801d2e240c0cebb1c8735e40aabeaedc830e71639bf8518bab6ce
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0x919127e44a6b8cfd39417b67eddcccc65da62590edcd77d9e8b61f042874b75dee049cac383a9008258fd3b5f5a51929563dc322cdf344e085a8a36009116f3316688cc7e59660fb21d6b58e52f7ab143ad601cd5ac7e10a3cfaa3062ee15974390269078ce16622a7c05b05a37e2577cb9b2276a3a101c6b44b46131e9a59b8b9c954d195b8b9ce10c8cd9e1ce9ebd785421c363ce0e2de2d25654c2f3598972bdf935ce7071c909790a4dcbdd785f930f319dfa80b3a10755e13ace63000ab9e216e698c6d212b0386ce9b77bbfa8b492216eeaf8d1d95498c6b29ad0666e2640d9d328e89f85921640ceed89792cf2e42c7e44e64e1c226b81e148240972f86de461b22bdfad42ef5172f7c19df01f60d3c6995084c4c811cb04b5a5af8a04b8619af525f2f600920872862a9a50a666975787ce9c459ad694623bd7640100b7d1115ec9
                  else
                    0x2ee47bd9a49edca5866c5e506c12cc987a48c26436cf88f7642cd6a81156dc4eab8569e71deade1477c8a6633c44beec472dcee8e75931d8f5c490a3f85873973891137f80064ad8b098243baeddb2bb37a4d05af0bc1a19bdc1edf335fc676d4e1f55d899f6796ed9ec6c523b9da34fc35348c648bb27116e958c5b498831eeea01d711896779c1a61b542a3d5b5d6d7c480b800275d751750c2dc8e351a2c78aa679083b7c93ba587efb9c1f7632bf1761d8adcfe5cb3bc1f53554e445b62e72c7059b0d13d3c505f94c9f1d5ec3b2da5105389227ac7e990efa8cd0d4d8f3b0ed586c95a7b96c0003fc732df62d60a0706399c737636607c01a5bd730db982ad8d6cad232e39e76111d37046d6b41e640ef21c7c8f454cf60190ba6d3b2552325faf7577d761b909f69b28bab613bb6a9756cf933f08037b25cfab69ba8dd7a481b57eb
                else
                  if c < 3 then
                    0x8e603bc9415c8e31060457a3da4a1a957d913715eb1fbd541fcb97c1db6f0135f653182b029d7f34bc55fae9ecd1298951e39d2498275f92c5532925cb08b985c9d39899a5575d244c4d9ae67599ae5af664403b775b5ea18f1b1f7af33591d50910a9d6a5115a8af60eb0313a91b0b949cbca50c1988ecdb92580f15cf520e888250569088f0f02b9b8d1548e28b2d0c6e9ecf9373dcf493740d5e0e48cb3f2757784a18551bcdda3cf82efaceda23473809ce0df2d91ae721663345bb2354e41cb085a3b63b55a59de926cb686a2087390eb5ec880a179f9e2984540daab60249c859c8d9804b9bbb4a4142931accbcf49ae54e3c749283f32dea84f046f1f7d62910142186d01d9e6e8e87d3951ac091a7c5ec6933666c44437c641d105b65d04942f0fae59843d766505ebd8daaa996e40c8271174c9975ef7e8b08be7d9dd3c749422
                  else
                    if c < 4 then
                      0x3e0b5870dcb8e46cb22530c3e2a2755a4324869029a246896e9075bdf5a8292838923138aa5ea814e1737e08175259f28df613a32d1660d583b40f014c112f6f401fd78a0bc1469875ed5b818245bb76d55dc42491463b5d33dd148036d63ae974440ae2ebc62b49abd4cbc5b1d2b4a56a6b5d2099edb1d44e036adb51072fbddd1528518db54faf15ae867d4027aaf1ee386ecf175ee425937947f7615e82d49e28b853a716074b353d1118870aab84e4789ecf908cda391d2486ce0132d012dd5cde12213ca79caf8ad9e2aaaaec20ba37d1f376a943a7181c736e32afa0162f393c1cc9dbcb9a756eb1400f99adb090f4d5b807131c72884b966aa72aa6ef70d4a4751e66986942795ecbae670c791f47810444fd0637c93b81ce2955edf8b53b47e7cd366b6ae496b3818af1264c1881ea7a395c2a158d295909c0b74d6e4a1fcc2086d
                    else
                      0xa032382d12f7c428d3dd9a9a73732cb1c86ae5da0aa226cd183d2cd505d8b946759203250e1c283dc7003f8d6beb3e26aa56b6e6aabb87cd92c5c8c10986075e56de6d48c28085b1eb10a46f2df360735945c0b753c71f40f65b32edde475006e43244d1a8ed13262d61c1326807361015e11bb89b028ce886deacd51665a6fe90b7bdecec0c4cf0e6297ba6aa31b7e75817e22266adb99213738ddebb6186e866e1122f357b0a4f5c44709c17e643bc596d18eea290baee11a9c53e083e0d804f89cf965795bd1526daedad2f294c70f04993b38edfcbe2ec15f2de92916d03d49c6f1bda5aa0307c7aed1b7c32f507046a9694b0c738b53c16e507479ab43e075f9dbc8f7acd06c94c8d11e828c1766bcec79ae1b021b9996c397e70841af4bcb61bae4508544eece592dc835d37705d44448b0056a9c2bfbd14229df610b5f9668ace62c
              else
                if c < 2 then
                  if c < 1 then
                    0xc90d924ed6a276273396b196e0b48db9fe14167787f27c22d01174780e20ee8388a46d502529a0c9137b36a4cd00aa64f1dcabdf2db7000cef5c54c058608c10e618521c35a792e6d658ecd8c3d4d2d60751c564dee895a1a4320a304259fdbb5cf75b722538bb29f3d9ce1e96965ea4d80609845cf13ceb661371e06936cda3330b0e9f18400650f47009b7c170e33bee4b8a5ccb86e40ac1f0c0d648a9e7e0ac2ed1279a07c79cb9e73371ecb4236b660ba2c0569d26883852669b4c2722e2c82ef905ed38a75b037711c42a2b2b78155d56d35e54ab1fb1cdcdde840ea3746f22dac555165fb717f45ddaa616497452bad32403022161765ca55d482bc709ef0108e110af95a593c18b3a14abc867dccf7e87463ec406f4de776eda0cd0adca7bd90453a2613bafea6a68a15d4f465449ea3eb2ea7796ad291c6b64703b59207fa90fc73
                  else
                    0x6e42aeb20c5e424ea083b3e94d4ea22b73ea7595d91e9650606d73d9e4a31582bb9cb55007b0b730ccef602263acdb4209115c4bab1ee94900a499e8bf6df3a65554e006f7085ef37c3d3539f29ddf45eb184b1a863b0be766db96a3e14efa7c9d6e8e39ccd8b38ce84126b52185a5cb19afc1baa57d7b0b329d2ee113308765d526248e59a8ba72b213126de5acf0f87e874712a97b005d451107549eecb5c6d0ba52d593de1bca65271e7469d018a4271019daa428293203e59cfab5d6588e22f419190ce5da30a9ae82f0004069cce9e291399df113d6dd60085d59808518059ddd86063a4b593b13e450a3b94c59b88c4bc7664ba6d2702e84c5af65211723984eeee852a52b86f0253f32b9b42cfa25ba37656bd10ba82d988247eadc9a50f7f3c3588021a7856f598a0b959b89b2728fb91cb49a1ac0f8ac21c86c1c7e5c54fd0b997
                else
                  if c < 3 then
                    0xe54cf7c358176a4c4180d4358096f2b0cea33c11c684dc5b42c2080d8586e0196da61e43a1b301dd2ce80c8c481c1efc03a4fc09c458a03c6c4138b5d9c9199015f3af583494cc23503a0a7863856840dc590144707d92ee82f76a7f29facb3297cb09aa67582c859e096eac985051264594f758465476670d4e3066642171eefcce759c138f530e85ba9ba45b381028e1acc85546c4d885f14f2d62b16e6ade34b1d0734bb7d815a51613c04c73c6c232fbb1b0a2e42c0078bbb24962889e17a04b61e97833d28ca895f2e067ac0b2c8c00d67845012175870885177d182206840bca9b48d10d267b81dac2de283032db28d5811197e7892afc8400ac1985b22d6415c07713f3a69ed7330b9c46ce4e95e6cf3b60c718718c6eb300a21fc5bdc33fbe0d4dd698e6030075b65235f2fbc793c56c6a4275feacd9faf145b643e5ab058c17b9
                  else
                    0x5cc31215bcca59c153cce254666d4f8a3360748ea0003de69e1b97626c7b4f36281ef1a3b02a8706d52de67b296a2c2e27203656bcd6b895d679f8e628ae4aab69697ef068c61171a2236ccd5e40613dd0c5af28735c7865ada362c31ab0a0676aac325946161b12c1d2b79a97a77cc6330f2dfa780db13150ea596ab89652e915917edfae9df69b1b840ec425b39c6ed8369334837b6552ec9049dce80b78686c32c9c5730fc5b5d1be1fa288df8ab09cd7aef58d2dd0d34901eac731713ac472213c664e6d813b63e4a5a30f3ee02acc84e2c6ebdb3425095a5b6d7eb08aa31b5b22e486d3e6e23f2ac13af221d8b0d2692e6a4d9a3ba423b0f3e816b8f818a0f43fbb6f8e6ed58ce1f6db349a8b33e19722c04bb71c221829f157a826a8854c55432ce4d37da09710986520609c553b8186ac76b54839c270f2dbae53c84915db6019ae6
            else
              if b < 7 then
                if c < 1 then
                  0x3b7330602c1cca8e14b05715c482439481b169b329674963c68d2562a17ac2d063f133409daabcc169ee42499badb198b4cd32434e0809f9a415944612c32db94c541f5cbaf35ab30b79da7ba8b28436da09678a6ba254522ef4b1634b4697664a078738246ea50c17771749860d5d7ee7df053391e187b375e07262849f98730955a1e2acd9dbed8cc24cec24e01ded2c7e98ae67939e389a1d110f167a45e4957c234264f2b90b0a2eb03fa5328f76024292336c283791e6665f4c6b44f8fc1861f3cd23a1ad21fb2d24fb38262bb278ef6515dc84f9e53dedd74ab220e5e723794117b6d1a132dbc3c1cc4760404945307cb30061ea8140ae02fbca719cbe7e76cec91aa072d4a44ec829e9b9859382715492ac89dfd1c94f866ba909e77b32a40db534cc747361cf1e0eec5bb9670445e3511cb02924e68a16a3ce04ac4d0640aa5b172
                else
                  if c < 2 then
                    0xd9768ce7ad217d042c6c249bd11b8e1fb57c921748e6d3afd5e730bd0b0cd962dba6f01427a2cc547ad106145219ea5c7232e4540624ddbc9d20f179d112b4372bb0e2512cdf26cce287529603b0697a110f39a9480921548f1e473d73971954bf4c6202e95e4cfabcf3a5500477cd68e26ac058768b74fc73566344cb974a4d6d15f6b6d1866e89431ab469d83a86a50951b6046d1e78263a6b1983e68bd7506b90e110ce916be4ed149d6c540d3e5af4b9306e6dc990dc9ba81f86886a431d9937c3f27e7919ce176946fb3340b6626e0ab19b831e58b0f06de261e52f883e23d485d8219145b6aae59ef62e62072c7a8341e45156a4f9e069be9d8fa22964515ae558088261ef4ec9cb2380a44324aea15784b529b22e6021d9c59e3a6e32edc01271a24406c611c006f9a892ee7b8a6e56e86c254a6ea579f155101cf30c17743db5f36
                  else
                    0x6fb2ae9bedec8c41c271e6873891200c610494016936d650302ec9c0d209242bbbc1760bf0df3e5a84878e02bbc20b5d928816f13e476e292de6c9b5c708037b145ab3536baaba1b7142505334fbeee94452c5308fb10021d1d972c0fd6fbaf2e0e9bb975912d15dc38928231e3713b52a05db16bbb26c6e8b141af5b392506a5171c59320ab15a1c64cc7691669a3c6b373b3446046c6b0a2336f7005226e202ad4e369bb8c920c57bcf8c6dedf1c9b3e93a99ba142e8eccb8234280a28c5f5b793a03502b3b595d6d929a284c8c83c31a159bf7e9c7df1b0a9f5b343061cd57a2e8e9ede0803e7459003108ba3d330070ad00c8879fce496f26c2aea0225dcb62c4f7c334f9893a52480f639076747c2f59595eecdf4a57a74748ac9af9b88ba2a53a2d51cd6f04066d55bfad75de59ccbb9888c0b06216c545e8a13a5f223c440c07c8f
              else
                if b < 8 then
                  if c < 1 then
                    0x19d2725e7b9fa0c68d096731cf35c77309b8814cb704fbd21e391d22a91c4a947b722945f370182ba4b66a9997ecf76e2ee500391eb96f3465a5bc952a93e4996df01b82a62b8bbcc2c96a9ebc552261962865d3d80544dcb48e8bc210b24e8552a50c72b02e6a257208042f393de82ccb0dd8b8042900376e83e7bca01cac1daf75cef1b55862af0072085eed772270db5dea76a215bb8321785daac5d09faa695bbe7a6a18e867419868638c246a571a33a169e742abf0dc6b804beb4f8817964ae1987b27158a17a85c1b71527adf284beb932fbb7541637f26a187530ec0786d578faeb9b10352f02f2d5199e9685a72cd6a5b2926a9910f2bd24f4969d52627b5938cd121aa55e2aa92251341a40f13999652dc3a2d8cbb8274025ba2d4dd33d20f756ac353543313234ec49ee314c93197e5932d457df64d29bbcd9fc9493136b7787
                  else
                    0xbe3e45062abc20965cedbe32c30595be956dd063db31b22d69cb8c3eabacbcb84187cb205e041c2399006a16225e349f7d2f0ca6f1ef2473b3e452303350cf9de5182846d7af613b779a701976014135a8ca4341dd41469616697777e859aa5a41cd666d62ed572695450e735777ace161d2a9e3ee86cd061d29f1d0dcc74f7648567b12206d1dcc4a398713518fc60c7762a986ec65874166089a86ccdd279ae39d42db6e4269a1492d5bbf592ea9b5e028417211a358a011649c2ecede93c97639a38c8f35f1da8fe1f30e21165dcd089c0243237f9b38e85e3ac489d4d0d9659c808edb19cbd642a56cf492e35d6d88e7ab218c2f3829c45e4d2db9de8028e22a37381200d9e7b7a40b1e64758866f759029b50e3d6c291c103116cde37e5c35f0d06b94a833d11e06670df02e0573849e6fe24eb94c8d42306c22c9c0239d5b17f145b2
                else
                  0x804d5a5e51ae368eddddbed45f00322d4b52ea787400ee90babf2f59d1b23c75c94a76e14040d800f6f4666359f12507718c9327a8402b23ace195726b6436b176cf44ecd8253705b2f47115128f6e807ba3c831007be2122e376d99ba52e0259727891856d02a62525cb62cbeddbb03b3dd50cf304cacf34c5e5a88d69b7598ce6f9c312caae91dc5a80026431a1e1ccdebe3d23550508e6a92b43ab380eb69b4119ee33c9e01e8325535b819a06b2549c3b4e47753e3c43ec5283c957a2872615e9f5a0bba09ea0d8261345d50a95d7b9206679f830478f0130563639267965f88865a8da4dd7e85b91fcdda6f7a9590bd33a64a44c8900b430bf6151c38ea90395e5b446048c802299a96998ecf7c5898e6a89d3e853eeb9225236393537bce899bc0d4c7cf6dd4083351e267cc61e37c4702245381f74555070463dcbe020e46d5f54ad
        else
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x5635762a3739898e9050646c94d283071e5de060861644940f1ec035b128461be58c98d811225206496fdf1ce7ce3cf2bd7767d24ca1547948083881a83e7085c91b41310cc5c02ac781b0a67d2e415ac8bcb1793de961311edf89ba901691da00e391eb015bcb0c88a2b8e3530e81191801c8cef8268eccea0e20ec8abc123d108a893aadb313b81a6b1e99a5a85b245054f897048b533065326c48ab04ea7f48b3b158a23b652d898a3692b5ce31c3f6bca2bcb1090b2ea5380cd4556eca9846bd56d6bc64824bfa8af08868c79ac5fee445a136b8fd362caa6787198eb8a726b5056a010278a19ce7847234895b0bd4fe73bf29f40751d5e5e49e850551cb177745bae9871464da644e1e647aa560130d52b186f20856d42057882f99a67b154907428702cfcf200f22dc69d379d6376f854f03d5f3af80df39909a2be893711b4682d07
                    else
                      0x1e11c01fbd2f74cc31736e8459ebb831f422714c867f0890a445743d6382d132976f906963be4cd2b196b4b6014ebe92b468d0ea4da535f8b007bb50ee56169353207ef77675960ea83bc3592ab300c4e265c1a8c196e35d7d531a9cd684d0067ae71a2ad7c472a78cbdb4198a98bb28a4bac67254e878e924943bd02f1bc8904f3474fb3c7d970951ade5b193d403d64d4f3128225491ab837e53921af66ecd9947a5ebb616ea39979d015581ce34f2bae641f38ac222322009e30befeb5bb0824211f1616d3771d8af306c29c5681e12058af90ee93c1cc6c8c274b11c13882cba0996a92a120404779ad6274f24e6a91f1af0f625a2ee1fe4ec9be55c2f7514441637ace57665124b47d683a69ba308008f30e0908595ec49c47d8a17817ccb70f3374a491905e6632bcf53cb6ad61a91e9701d88be7a6daed7387d52cce1efc18c8024e
                  else
                    if c < 3 then
                      0xd088eb5525187a0788019970a1d6ebd17501854be50992b592eaa34541a32e6b86d19a44cf5bc01134b31575d4f0515be1b070a16ebad788ba0f1096e7359f88a59aef109939724a232d05e4fc0990b11ebcb2d5d539605e8dee01f4cf1f0f21ca7a85a6942a51b8b8e48ea8cd353941e92aa97a418b4aceeb623ccab6ad134124e57de7101bee11dbebea9a4749a0450889e1758698cf6a4fea84b14dba6b89c6a8ef859990878384a9a25b6122d357298072b6d819161dd06e02f5f142d4f453049fd0d96ac86b54ce7af8c8b0bae515f0aabb8b0c622c764bb0101063483235271962c24a336b0e16695b42cb7e94605700454460a541c6b401dd90cf39e980ed5f081d68adc6b1994edcfe0c261b924225de3295cbc19adae9a9088052dd1e1826e80518cd6a6c73a3e19f22e69ab8a8d3746ad04e333d544de2950f3f9aabb1fc68158
                    else
                      0x9cd783515f0a27859ba6b0857b17484d018baa29622c51b4866161e153a94d3616d1f273b8298d13c86b0ad5802cc31d07ccab59b7a3194cd545ca2a6f4e61b0a7d8d4b299eb755983971fc242cce16d46ad2e584ea42808c710bfa64ce9e4338028d7dcde6138970f328c02be3805ae3d952de74dd9b9dae72e199869af64b0d5470769b6272437aeca01ef2e5c741b796410ba4837809c87a564209525f191a23438cada78e6359d994f46cae2e99352b57d6888fc2b9a3e65a18e4706cc7c1853b9765606ded3338af43cb6a302cead101ae8dea564a4d5f84622e319d54c9c99b795ab5efbc8d2020021eeeb2e27b168075ca357162dcc591aa530f2ef7685e9f26853c3c45eaee0258e4dd31b62b440ec0c24830e6737981a599e31a471ce9a4b65eb6c9d2468949b9ae9319a368a9fa21a801b8bd2a50bb1c2abd4993a356d97b86e3
                else
                  if c < 6 then
                    if c < 5 then
                      0x6bb85d11ea4ea26e7b15009018b2a6ea23b7b324c282b2a42a4080d603d8e3008f753d077129626503429c5042d123b9070e2c38b28512c5ca8b4dad2e88fbe8529cac29f10b5becea951115d8880bb01d09cc2f0ee6d975c01e732966c7af311b686679bb42aa6c3508a334899141654c9ce749991c92d2e15c0cc516af94cae43ca00e97022f2240d64f97e6d9478ec088379bb9cb52b611b77bdeb60197a5add21ecca526f20a40b027be256b885195ddb2ab28534441a513160c11a2f5f59b326367a2b7d19c46d6d4e01691e0187613e5addd1da08a0cf70c08faf1213893e866cecdacee92b8622d5715ea23724a446bba128ab08a39a30d3a647bd677228c9d176b7cd5264a5e7c88734b1f99b39489061875bc2cde9ba10e5371667269432cc2230c8524adf321b9e818f892b7c5ee159805e481e82e4e51485ebf4d6491d68d6ce
                    else
                      0xc73c169cf4478e5a513913ddab9c80dfa78c8ef23bbd22e58f8c261e0d5be67b8ccc634f1cc86773bccaade2790e255eb0216da9c1b6cf6c098bc12495b7ce6e2c2bd683198936f8ae08ae8b33d3c32bd5c999922352e592b789aa120484e3479a6b458310fc6b27bce89a23a980756a31fc093c77a32841f319eb0a42e0ea68f50f4529a6d5cc825ea4c9c24ae95c32bb64013e63fc5a0f1e62801c4d6da85425cd3b90586451056b3a7c27ba12d1eac8686ed5f2061af1d62092b976ba46603351d7c8d7debdd9f4081e63b46159bcc95ec0de93330eeceeb9008e875a187012a98ef14428964ab49836e14c3068491a92795583d192e0e99c5e524164b2ec7db4de66e24963cfd939168dd964a4f4f954e24ca2c09612aa7ba07456b4694ce6468d7014a4ea4bfb51a7aa86abc3809218f2531e9b4c7b9e2156dee0f50aaa2133b8b9dfa
                  else
                    if c < 7 then
                      0x9445c00af0cd25948053155a293a8c61bc91008c063b7b073056efa8a5cb4e77aab5cbedb38911e7a6b5735725807d3b30aeab6e09695cf354736987d9445f19a846ae3c4531ea707e941c5d8b0f8268acd011d348d98a51dc76c3091bba6b3cbb02ba9092636fb20b6f9cba70487642e10116b8af7189914e3690613c578b8561d1199579bd39adbef7d28a59ef6e5938dc039b9c7c3501763c6e264d282b1a56d542ce0807755006656aec3d90b6cb513f0181758048bb0840244c3319d84c4e84ebad7dd69d075d27b8e45061d77930e8474cdb2f1ad398b78ba3614e00572b4c99a4e9d23cc4f805a4a47127514a636679ceba9d4c28790795687e41901e84cae9dede8c09cc36d611c6af328cd352739700da922a2e8121491840d9a4d6ac945f4f6833ea13e6c840bad0ceb06e4a865fcd5c708438b6cc67561edd6b10088b4674733
                    else
                      0x8c760783796808a38a24e9f79b21867d01c7571e45e49e9e55b82bb992406a6b68eb38ee9297a2c192aa49f6e20314b6d34b55b6e1755a4161626817913e0dc5a2c0460893c56d99e2e90641225db10e38129e2cbeb6b95323cdd4728588d0adddd6cc6d2e9a577b63d8e899e74288b3669b05a605c3024f2df897be20803e4cf4e0d4a3c20ba94b250125211947633ae9f1aecfb2a335b451b5c5e696e1bac03a4a48e02f1c27cda805974f22b7326efa48c02aa345128ce88530baf65132f895accf085f0dcbaa548b136653694f4267ddaaf82da53582ca7831341989504203b48194218bc35adf16b40e6808972bdaaedc9e0bea51e1a3dc784ab4fcd46d3964cee5611ca01e6138ed6e16c29a88a536aecd5154ab786cd141c950e0d6e28e813152adcf9ddbae5ac01c71c64ebb2b735652b48037b53a4d2508ecf8d5729c170b9945e
              else
                if c < 3 then
                  if c < 1 then
                    0x8b707f03a26a9084f8115a1875985de306b930277c95e360aca08d10d5ac2e2cbbc31a220b3c85ce5e4cc789d0ce61f822b338c66ddd85b4944550cc825b5c41b727704caa28a5e3312ebbe97e34866362d7d70253718ba0b736d10af3ba503e8711681be014f16f2ba46fc04cc7c6b282c5a3f02b9a02b84f521177107ca689b446574e357568b9d0a0485bc6e366395eaad450229a2839838d613516af876dbdb533cf39e9665be1225a98d307ada29141efbe05c00eee3f11d589fef476a4dabaa58a50a5db091a60a58ac61a5aa0ec76ca8919c43d6e6fdcb9fcd8ca2f9fa6393391538e798746ada50daac5c609ed7fcde1befa8bc17c804ab6577de514ec580de4becded3cdd83111c7f2648859ac9a23cb5998ea293c680c193a96c64584695b5c1115792d497aeb336187446183153669ccd0ae70aa9a684c836acac689cbfc25b
                  else
                    if c < 2 then
                      0x6908783dd99ab872e88b4455aad4bc027bf60eb6856b07061367bb7066ef17cace0a25a0e53a2d852df9e800bc264b5a4b9f1f9a3e01925088d9d3d343536c4ee73b425938771ddee473f00ea291267627c707686fc0d4de7b8601c992a4cdf1b99f136c24720898243291010bc3dde4042cad7545d362dd1d5e5edccc4e3488283b26751f38372a76926559e8aa37f1b691a94f21a4773914e4ada1d677b8ecb3ca340c6cbf85959cdb8144d7c021a76048e0723d2a41a59eaa6c5803a59ec6d759f92db38b8f13a460772b3a53b1380972b4546426965624bde80d1049e776ee04a8deeb86180c8a39074e6a01220c06204ad92bfae9cd42ddb4b7e451b5015524d89bc07990095821f920253ab03574e8ca2058147bb61440a3ab0e9c89256de7d509e871baad56bc17b0f229705df5c916a5021783de45bd7bebc6a1579bb1e001eca78
                    else
                      0x1ae6dcd37a75cb57ad8c79f7d59eacae9799119d996834b6b30a7a12e7199f15522a4900078dc590a78408f8a87f65e446d4215667e430b8aa8cf534539d2815fb4a7bbd67613b08492899c6f8faed67e7b8dcd6a82354e5fd6cc4908b110ba1a449bb0715233aace8a25db7b33002ae711e6d9c28329a325343947d57792192cf984bc452f5a442b2328fa0c6bbbee3c62f275f7c00518a3791bbb9f24d8dde240d438bb6706901423d70dd94d2c6ccdcafc50f4cd015836d1e923132b92deca856245f37dcd84826ea156e06dd17cc4204c36794256baed8d51377629838aa93658c9e71baa919064d047669cb6ac217b0d5e440c32bc9318242134063d9dcc29f602059042ce1100caf8192c58abac0a0b2b07aab42afc7678065ea23c73946e3d789034bf33b3c85404942cb85c59cad4c1aceb670b0cbcda24878fac422992d8bb386c
                else
                  if c < 5 then
                    if c < 4 then
                      0xf0f397cb89813d655b020821b6fe5ad9251281223a4ecf3046deb78b771f771d2ec7020f9b1528ea8c44eb13778f8c31b29f355d814f93c7357c1cc5e8e939498c873cf5696f3688352cd6c0729b577b9ad71c039b3c7403c8b8be4c403eaa935010c0ec6db65d9a5a1586a8b717ef9778f952bcac1d2c0793b56938b312aa635bb8ba93800ead4d7236c6d1e63b6a686ee65bb977d7e0fead14449acca8df77c42228432261014a6298f1372f2736031b10f0449346c3814caa80c529adcbe16a23d53c63091b08b0aa39f3aafe305f6b04c3be94e61a99a906dc6017e04e9e981000bc4db7b484d5804c0e33a8b9efe9f602b10582bdf382b8eeb1a976568a35b029532369756f102d8f7fa64112e9a1a33648cee9ba28988dafbc2c58a7164d26ba9c6ed4b616142d6555f085119dc21da6bf01e063ee75958e5b020e3cc30777c64f079
                    else
                      0xb69f1258d53d96c9a5b1041567db9ceaa8436a203bcd0a19df0574fb38112448e6ab1dc8163383510428d5dd7b268445d29b7c4d1c8010741a387cce438ba8f78107f6000468a17807422a08c1c8d065d9fc63b3d20f90702ae44dd4e0c119a1099483b681de89b6606a36f0208d443cba4c23832bb6c3466b8154fa50a6b96820a8b1a276e2c71d65865ac2b0d5387681df77f33197317a1420d52b3a285b0b1d14a85c4a676357b6b51a3ba011aeca0cca59531f391dc82f4b8399f814649aae897b6074a8ca978d5a9073840e2e804a3e31e5824448540bad86c51b36ea8ebba10b6836f0c02b7d35fa5c77a2e19af7d3c84b7c9af2d56411d10bd59b0e85d49c26ecd2c812f548c0d51acdc876e46668cb075ab458df09df15e6ec6d8a89dc4f6291e9506ae33be7942502ca09214b47a1317f307d1c897863e371e40a61dd345281f5
                  else
                    if c < 6 then
                      0xd1810b4b80b17d321d4bb074c32e8e6a3cfc3806271ddaf0efa87107c23bc2a56b0a2aef87074c7f063bcd2f121a2dd810616d8b7eb592fa6c3d20a8919d80c2fbf0bb30d08ed58b3ac33093c29e0444c2405237e2445d41562210970f6374636ed1178450a59e214df1d8b37d9f2cbda48a0ebc43c356f0798c5b22cc4d4e39b6954816bf00a88934e90ed16fa8da17ab2d397e102e4817412e5c723103d17b9837ecddf17c162588c1876243373cd21acee8f61c0835e0304a385c85017d1ed4649e5df1e0d437d87b76343f757b3f698ae9010c722569133f0c0c0196b0d42f88bc9b29ca067c0ce425b092ea47b80306202502a662417c5ee5d9c88d288ce1bb488a15cc75fb1c57ea3a61a568bc8b7648e2224f30db9902e40f0fc66ccf286a8fb492f0aac2fa343e923af46d31f1935cb6911795807697b7d3600d5c08dfb1cc42419
                    else
                      0xac908f2a4118bd46916309a7d7647130a86e3bb24be6e272b3379722e9adaa4004397a9155f06bb747947a5671c196c88ef352e8606805083b56b6e45d7e8fa9f862d2fba725bd0433c9174554e931ac38a008f89426a42dc61eb7cc80ad15e485484cd0e1e65df5619697a9bdfbca63a619e22554e0f812994a6c2a915838a6654e32588047993c50bbb8eced84b2f8e552371bb90fda227cb6126d88f1248d8a4bb00ca750931654fe831710b125ab6d7ced1458698d829d530eaa23bc08c0a19632985331087e06a12871b2ac035478358f474f34f772c928362cf2ad4593ca12b8ed31ca2481847c15f3ef4b31569f1912d9f6c17ba1801cd13a989303d6675b57a3baece470e447aecd07afc62b6d21a7007d693b08db26ee014404d5e0d1d4d9c39bdf6c694294d1574f3591aad47604a1d984ab179e78024d1be0d604095c3203cc8
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x9e5696c66e5b29ddf7df62cb2693143d6c00ae0e599ca94e99adb2c5f5343c424132e0d6e380a40ef028c725d13cfcb75471dea7055fc758dd2f3397d25c8c897ed84f4a7c88ab844b67548eac3c4026957f9c2b8f415406f352176b5b83a8c4df924bc2b71e167969bba3ceddef0ec260b8ce2455583e3165320c1eca52097a875e60c4d7c071e01a9cb2d4340e0d3c2c18d903b55aef38f7a6ee30b9651645b4ce117c080a8438ec366f6b46a5c925773e5e316116a53986d79930e108f4427d598b3883bbba67b51eca17521e4544ea636c1f0e2656c243405bb82970b912a175070cdd3b756a38bc3207501d31ca24f7b418cd0f1071847dcbfc1803351bb8c4cf43b464f8c18fbc620972a4ef62259ee5daaf6bab631768b07ba4b32bd2a80f10dd09f8b96d1f1b09a05b514880da40acbd48af61e4013b77050e58c049e595f9316b9
                  else
                    if c < 2 then
                      0xcc58571303ec5742ceb43eb27b669d190183bccf2d35a8d8b835de9e317b3f12661bb61cb4f2e21598e92bc14fe4eee32f6d538853984e59090090927a52c6ae78e538a237b4c8b29e6032a22e93f15727c4271951f2a1823a55a6d925cb85f6d781161f7711e7ae3b57156f21e5246f4c6dc885ae6e77aa7cb2f13c8eae5d10ba19fc29e69d49c8145347322766fe7a799e7402e36d9e33e4b2dcb9845b7a35661f34c947dddc297ae9eda6d62068f2e068507959cdccb848cc70024f279f2e2cbb6c4c5958c29913d1376a23b34380fa23defce653272bb8f71c5a9b942142af21f225623f00ce1082e5075a94094ec2eb3bb58860d9ff2b345ba31b39136ab7e2af327a12c273baa89296d2c161669ba633a2cc3c5f7afee13053c67561cf12801be01d210d88f89bc671340ad16180d72e62dee80257862ed238cc75273037c1d0c75eb
                    else
                      0xa9c46b1607ba51b3764711ae343c951778d8607ca21b48296859972b41e6f15b8d9a8b62a0edf547577a75279a7f65e5c9630671b4a05a1d94a6a3137a494831d1ec21b1442c850177606c3a3d329674f2cb4eea2035006c8cb51487433793112e2b13f1ad3664f1780962f07668f1701b2304e5de7fb068e7bdfb931423e642eef0dad719c5707ed8e733a1d905a50d03aacddead1f62e88772fd4d72e8b034fe42ad6eafc53e333611606d8720b3bda38c8e5a30ec757bb8f79e1936665a25109e1ac33b768b3bdd7e21660ba8d19537d2308c372020a2bac52b45006ea147e268a7dc3ac45089a89308d7031f2a507f66d33c59b888ddae6f58b4176234edaded3f22b8f1e8dfa6fda3983952696bb87aaec41d9127d1c83a94367955326cc26c7851cd8e0af7dd3a3d68cc9e2b5430a43281939d568eb1f78415c076b8e75054940cd0f
                else
                  if c < 4 then
                    0xbab6d681023cd43a403304b2b6a92195ce0caa9919b1816b34cc1694dd30161792c0840839dc880a830b1269044405f4a7029752f3f9eed6a8262289e028f310a61e9111a9d57d04bc3176976a732c689200e11c8a650f7297c42c4604a3858b2b033820b468d5246c920db11e5e960993f53620020b582c1321778bcdeb573e56254598dfacb4ae1828d39008470339037ef779961944a3bad069dc39e734a5f1f090fccf25ee80567dcd2e683bc1d6c4d794a0f0525e93677183a5c778adc59b31f63f3599b725b09195c704b6fa092524c307d9c8965ea92b9d5948a2c62d0d4e4214855d6e5d5cdfac2965da5e0570ca50b0b1a81aef0cd15a0d11d96deca5b5806c4ba82c09ec73e01b0df85f9f2162ae9458e2dbe8eb9b10fca3251268e0f0a3a86621558ea2a052031f4cc8bb89735312bb8eb4efa6f32dd8a7ab89130e59f3e772b
                  else
                    if c < 5 then
                      0x1fa1c7b49976a382cb6cd656ebba49b9694bd83d281409dc1110fb3c671ec4ead94804766c564ccf3b7c0a0e4412451d6444e9ef6f2f5b84c02d15b2401c5892ac6d39d861a748f11c3f22a599e97a361f4781f17b3b1bd2a40e12f9f079f8b7104601cc74adb6d6f93cad02a8e0d1a48e53e20550e1a5b5081658cd4626ccef1e6bad60a5651fed7e4873a08a52a0a39a8c835001ecac74a848a298ac668a84a51c35626b845c70b84d46a1763c3b1c4ea84eecc9f79bc5f1b6623682bd1a2648cccabeacced16042a8c07523b7b582cdedb6fda38502ad4d9e3091f2fb02f9c01dea0aa2e4c3c3c12eadbd68b96f1c2f79ba234860350ca4db94864333566549247a9c59537991b2bbbcb04a81c4a4899f4c5c71743152d2e7daa2b1744c6e730debbd1c30512c5f4469785f1c7b02b86fc999616adec07635b4bd169109bcb6d9ed25ce2
                    else
                      0xd778e3aaf467eb0d629f7e6d4ca160b4fdc036a6c85026eae5b7282d0708185eb0d770e63cb97690c5d398d6cd1c1393a896266ed2bb71dcb9c2a49392fdb375316dabb54679d1a6475b045784646b791d5b67aa5a2826117ed6675ad8be6cf78b7206d879abbefa2e3f086cdf492fba5044a391725ccaf222dc00e55a5a96076bb4385e777a64b3628b3ec435ef529f899211e962d3ee182469c47c1efb9296c3bb9f7ac3dea288c8388a650b01d63b52045991b17ad815da9e7b148855d229bb15389612c91465b3d1ac5936c944e6f9f4a8a99022bb2b5bb372cbc346403589259d20b8c225bd74486161f03f673316a36b6f383b00b92b6146df30850e0df6accf1a731b5ef61688cd15b1c7c3530454400d2566f991027cc67719b19a8b10894e96f28e19665b26a638e704c1b5f8a9e5a385cde5b60a68d7628446bd1dca7f891a839
              else
                if c < 2 then
                  if c < 1 then
                    0x3599faacaeca728d2fd5429745f5274ab81710c71249ba745e78914817887efda20b7214c8586c989bfbde2f011f0ab084b98e5f32d838900209d8fa04b719c293fb9564a1166bcd0e8b1f7132c1e387dc72b20d9c7aeab49104d4dcaa60e07a48bce44691b42e08b53030f66ac9f23d66a33cff25c16828014db0b2fa0fd28ba131216a38e2536285eccd7a4e69b762698d139e355857457817b1612a385f7e36adc6eb7a0e78c41b8d4207ca9c38ccd9cd956d63b5a30cabe3f1e06fc5ed6f9f2078a39b0f5dfb071913e76d53dbb18610040897c2d383c645c0aae547ae766ff38306f3224256ebe64675298430760107475572395da1fa9509c78d854eab14620b468ad5db1d34c523400887a591dcc3614930e0d56795994591bc0f86332af28c86e4c206d4290cb84fc9aa39ccdc0816dca4a9fdac2484f2dc77a79e8120e94b69142
                  else
                    0xe2b23418ce9421e9579a678a74534ccae1d7b319f5a664e92f56526d056ebec94d7bc40b19c48415319e94aa63ed0f24b411d444e6b5af5a9455b8100e62dd8eee5c1efe3bd6e60d5c42847950a56c63cb8d171c31d79330458f8338e4963a4cb7c64bbc6eae06aa8fb4be727318510f7dd2be83624169200eb82020c274e747429b37496377d15312cce6ce5da42b881811c1dd1cd26b7224b10576aaf6f40db053a48eba1e520f42c09c7ccd27ee86b804b10273c940e521444756e917b4f6b356bb38f70712008b2254f09860592f6d68b89393261e045bcf3b98001059a2049ed9d6834a6abed366dd66d698188111331d62f2eb78fca20f0c9fc6e5e974ad052f31a40ee729560de1a4725be055a0225db907291e40d7c10252c52718c271b774f0001ec782ef3c8c28d2f6eba13dde6886cc24e9d2988e663a8ab413a334d022b9acc
                else
                  if c < 3 then
                    0x5e8570e54776c4c1060999cddb23917a7ec342e500e67cf5c24956847efcd733d4a83d384810da58fe842107c64002dea870f11c52e76f566fc50a9f41af0c1d11299c2512624aef91cd3bbb56c2c7b3250208f89a4ab18288898b1ea683c9a2a492f11ba1d890a618730cdd94fea649a1b59660a7d349357add4c88a5ea92ec9bd5ad63a351491c26b19e96c02026cb821e63cb931ab064c10ee6c502e6eeb20df5672c65caa9f868e5e598a69c0cb833e33ca12c3085d0e8e8b2f02cdc1630382e9dd0316cc049b03904a85ca0977b2b363d3bb007b055e2d3475bbd50cb60d22ee7498b7c3a11b9e6433cdb7e3142ca93512e7300d0d467581dcb9604aeca0c61a0f499e8cc1310b99302bbdb4d5c7016d516c244654782c131bcca5a1d8a8da4c1558a6fc6c4ceb621ec41245a36fc5c89ede44465c3b698edc78f322546a272911fd00
                  else
                    if c < 4 then
                      0xdb630a18e6a82401a7323826c51150551494b9e5c7a7a8e736eed7d9f15a92b6d183ae034223138c04df0bebcbf0cce8e03dd6e87e95403b84724506e7e106133d80621d33ae6e69b04563a298bcd8680623842a6a781818a54539255bc56ea5872c9ee5b982dd17308e3544fbeccd6bdceba9def0a26e632b51c40905d1153a2ad6f1f1017afddc5caca244c1c765be16e196971130b03f95218cb1616758c888ea0888866fca6444676a26ec744a93805a294ba366a14ae1fa0f03581586f812e7c3cc6c80ea04b848e227a13894f0be753637388889aa5ec6149723c6326cc24825692641c85ab514ac35f36bce55c6f0956ef397d71821228bc2bac167654cf9fc6e05e2226824582a4f45279937b6f4c5d18d114b9247bd90a8ae228e1f3224082fa47b130ce78f061d71481e964df0f47720387e1be4749f1d5cdc76cc32818cd371
                    else
                      0xdd22cf24039d4e56c7ba93f9015501dcd16b91d76e89b9825f95ba6eeb6c34ec3b161d9ec65bcb81159633c2a5e5c81c81e2687dd7186c3edf03b857dd86e98ccec273aec058a8f1c0dcd7cddb9c1e0e16e280718cf252704759a6bdb15cd90f1fba68b933a9843692408bb1809cf2567a4080a4fbe023430d994b5239f563c225ecae1712f9139ce6d7531e371e2b78ae22c8ae02b4a3b4d74d9d96e01924ea3e9edf2c15025dd23baa5b3e19184b4c6c5958f725e6e5129811dbad054330b5890359bd6bf1cf818951ea92c2f638721bfce864d1aa3e45a681753e316e0b3bd11743870aab1ed4754f9deaef2593c84b83b309025335fe8b2b7d25e96712be3d1f597ca7ad921cd622f64e01287b955522fcbaf0496910d82cf255d954140aae52415f04a1548ec3d9de973ed57244822ec87e69b17bc032eeb388d1114b954974bb90a87
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0xa93a90b8c707ddc96c4b60769b3e7960160c80a56909426cce095d6698b74da3097b4027af4b1dd70b487a0b3721f7c2a0ac96329ae0b5aee691ba6032b9c18b590e03c2efd331057d8e0b246ef656e8eace11fad41e76a6a48b6071837c98e623bbeec09b19402ae18afa0399ebcde74b165c48faa9cd97ee3b57b0f90218fb22d7abee040349aa6e1e6224174d03b00fb57aaa1c00edea56a90b6c38f18f9b508d4b862874adf104573842864a0421eb95f50415fc7705ef061d671fbf189f8cf6ed88bcd4086dae7a40ace51e7296a4315119dedf03907a745d3c4f2a9cd546da4477273634888aa51b008bf31969e6ce31cb8bd0314ba9714a6c9b1b1f8007b19b899d4003c9bf0a8b7a882add6a04aadf2dbe0739652b874b8453e0428f726ba45138737b6d4bb0a7b4ec9d8aa6c9f19bb1341899111939867ba4f87253a5d03aa929b
                  else
                    0xe335b26f3def5d730f55dc452d1a3cb12a0c562ae30cad81177cc8d264c0e941dad78926a927e2a8a2abdd59f6e65d43849ca9b0aa6d6270dd6c7b269a0b13d69366b8b79d01be0846cc4793bd8ae90ad558cf36d2f599566edc57b7cf0255f0ecb047813a7bc1872b02e6d4c488340f1dba72ccc9790aee44d9735994b4cb1ae74597c4c75905c5b1520a7f341de991c9552ddd5aec15a6dc982953bcd470ad852ac105710505ad55f4312c298e056b68444d63068e456e441ed0a6a34e27673eaddb2909df5db722e06772d12c1e16439cc7cec9942b0cc850a3da0c39cc62a7cb63aae0298bdc64a4e1320cefa6b318356b8b6f2b8aed002d9461b29e30405774dded3b9ef741211e58e5621be19762a84da398b5b557454fd12430d811677a9c919e57dd5293dcd332642b51c71414e8d27d0c304d476850cf563aad444b1c21b80e885
                else
                  if c < 3 then
                    0xa01a0898772e274e412564223d7b951e40d9434e87d841bb7ba6e6293133bd07193928ef603962471f0754de088b70df62f8f92e35fc2c246559ada1eeec2236061993caa260c076bec437ad39c476955375b5f8a0d59003a0a976459e490a6934cb1ba6491ea187a0ae8ad896321c8967964325a9b8c511aa8ef664517bb8adb7c5035c07c7435d5a86ce610be1f54185c47119bc470591f03307eb6a110db3787216f45cd12a2d921a9eae8927db87cb9c9c07505993568506e5585a03ca1ba4b66abf5a9d34938746692fe395d97c7e597de215d151368db1634d9399da4de29d4af05d1bed38022733bba0e4774f105ee2b177f816b1f9ab55fa2d187c540a0f98479e2544ba0a0bb664767c98cd117fa09f75b1a7f07cc18ca0733c2d4a980cc7960a47278ae196cdc68283b9cf47968c03a795ab3b733451132879ab40f72ae80f2eb
                  else
                    0xdd6f0956075d916747c621e66636df51698d30348062ccccdf10a75005da469db193ce116e9d1fe079252a13681953b5579a13816564e5a6ca8b909c0c8e8c8f21fa06b91371a5e12dec8e6c389a209eaad259bbc8185f983d9ec37b32081a32033a0cc25b969cfee569f4e516761172c62cc4948972e7630c608b2a40e7149cfb980382414543ac457966218f10052a264440a4283469ec39021d500dfe5a516a5d9f62af6ac917eb73c7ee7e80a19ab94544ef23c1fc72fc1d29eaf3ea2952da7ec5e5394dde1772290a9e5f7ee4ee8b2b666583ef5760a3681705f718b8d3289985821641537d31d73724d64d8681227972d18690a716ecdcfcc9a560cc79590a26e8786155f57faa2d5181ae0de8c8a0e2b9468a32d2e17aceb7478f65f1e49357223475de2b34ab8ea6cdf6c870359ed8c8d32f37cba9ce25ac1e3a08149624a558be5
              else
                if c < 1 then
                  0xc490be299999c78b289849bf2d42361361ab360592fc0633c4c62c26502399aa7cd7b40788b3c2f4675c782547321430b5ec66235faf1265376fb06b8a89860fd30c2c9482a2759446e29d19986b5d1238964c23d6719596805403066522921198eedb5701a8efd7ce33a709ef5750375a84f10a5732346ddc0d6c42ed57c0267b737b283a90aba82eaaef9a85723c074c2d8b82396e7adbaf23a8fa1aa2c6a7ee1e3c095ae49dfba5dc05635a1a709c10642962903406bb1dfbd7a99de38e03b30f7a107b9d0304f7b09f4bb5916769a2e1857267ae128d54afc11a0afb647038c580fe95d5455dc45bce82d7b4661aa54d84dd1c766746e7349c9c0e0444512464811633d2454c22924b17ce7848d283330cc894e3b256ccdca30ce2baaf92f7b452ac06cbf80ddb79d4e79b2276260131397c40418ec3e93c22c08025a53ad55ba0f2ce
                else
                  if c < 2 then
                    0xe4a5704a251726a6c0c1a92b375e5051d06185a2c551a4a5a9ce25794df20bb49f749de7b07bd9e1a7de7f65a0b4302b2eca00097d693076fc3c99f5ab5af08a4a390d046251d2d1d2518aa8ee6936abe5295e25aa8456c7cd1b22a81d918cb88b57835ed49d870e2687a3c6d598bcd237995e95e18ec462e6192b30c09d345a391752d75f0c6f8a64d31198b862be9a6dc6d210b570a03154909dbb2ccde87f5dfc8a4ec4f366c6650355215b74a5ea1dc35b499930d915996d0695155fb3653f8706bac09a7a9cc8a50f3c6018e6c6257b10655bb2994c75bbd57b3b52b7449445fc406700700998b8a32b9c50e8e5b206fbe1f698c60aa3cf2de7d239b02541264043a44cb3edd8ea47b29cdc5576513da7ed025d3954f6c7cd723159ca9d9317324406e40a9c1ee1311610fa131b89412ce8103160d53f00ca4286f6b58d9620a7f0922
                  else
                    0xa0669554c8c660e13ae269f4b8f0f460a10ae188712d4796c83a411a9e81bbbeebb8b7411cb129f1c080ce3ef82217f5902ba6841860e07b176c58639623e5461ceb293b4dd62ce298bedd18d98b49254e97adf8d5e7af6a2000625857af5a71e28c791f397abdcba2c12219f2e1d96b62358a6c771477de8b78a6c382fbb69a93ced0c48178b349525c97654f68408ebed71ee4e24ff2c5e54a8023e650ba4dd50407054d726d7b8bb40825c0faccdc324d03a14c6304132709edd39c598971d5c1000c9403823f2796ba8ab180e6bee71ddaa811a55ea884db2dd2753359d131a431e736f9277104321a905cafaca0acec9ab1a2de3b27880c7aa2d6b1d3089845baf30b52e5a514da0f658a2b9c1778d854df3593b60731adc833538ee4f47dacaaa8b810c63eb054b065d0ef1e5748f32315f5ec59f0ba043a4f571f4cc6306af2a0850
            else
              if b < 7 then
                if c < 1 then
                  0x45c44d7a34eae02ae87b98701661984407ddace354ecf7d8ea96b25006361337068c4ef99f8976963ead4ccaa2555c1d356ba832a3b5903195151d9005b5fadb7eaea527e38ed60552c3f9e2e719dcb3531867f1e74120cba632c59893b2cb24a7646faf9550a98754a3753199ccea88fa88457d043c7ed8ceec8b3dff1ba1d10bea24c57314fc232213ed060ea375e4bc1060b6671839c78c117d2a844130f157455429a8d889d7a43363391c73135bf9b6c307c4c7ccdb585742670387810fcdba62747b6fb8d724686bdfcadcbc69cf1c42eab9b26a519df78646e3578059338d4898f26d463299c6eb97b69528ac070ec7dc463c54db898451ae47c1784f90b081f383222f2f510b302b2e47d4dce5268e4ce1dbce9e51849893e61a77aa1d4e73450d4109278401ba614de2401059d692a254b644939530a58f039298869fedf8de29b
                else
                  0x45b278c96a0186d75c519b6aeee8eecb8950c1050bc029b4d29a507ac76cdb01bcadd1201cac668882da730007073145cc74a372f58fb1e31e26125e557e8d2f67c9bec6b0ca3a4756d554be4a6944f61923a7f819c5bacac85b210e67b7a2af3e72848ec1b59d51d26694afd51ab532365f6379c4626d1cf2305e38a09f4ead561943b6510321564c4f528441bf432b4e17276b8cfb315b352660867c3232929229ccfdc28673ad0dbc3515000092d8cd144dc801b69c8220476f21d8cbccdab0aa999dad9ca67dddbcd43bc458cf6ca2267896c62e678ea1d9d57e777185e28152823656634dba9cbae72406c762b4ec41a20a7ae737b709189b241313e780dc627b49b660b4f390b6fa31854d0ac3029dd461c746d41cece716419f155b203b6981c271667da0dd7cf31c55013b2c12ec26f227a63df7011bd92cf76f5a17061adf171a7
              else
                0x26c623f34ed0b82a674b33efc7426845c800152895ef1cc14ecb64c5a49e2b294ae6d32d9e1c0ac0a960612a30d4d4e52ec58ddf2da975ac90b0fd32481aec6237f611dc9ec942eabc09659777f72a70f592faaa5434a31601b83b6878d02c59239a2320dc03cf04b7996210d92925e2e89a7e4b298de81b8dd063a4aefbd9b23641bedb490a09df144234fc331b065492f99780f24ed1e0e16b6337283703dba2c866c5c613417c27368b5aa4dd4c5d956d6017b6787c5a3217b92add81cbb1d19c09e932337e6ca129ca7c7ab9fc138e524317d2e0dc9fbdb4d2a23a716d009cbea7115cfc1fb00ccce183e6f18d6613b2b62d70a31028a7dc038ad2cda6a7212da8755edc96134c355980b1ddf22ec47f9eeb3fbd9f313bfb5b5d4cb3c7a88929ad67bccc411bb45c1d2505aa1aecb2fa8e87f54cc4154258b7ae071da13eab48031dd60
  else
    if a < 23 then
      if a < 21 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0xd71c5356ec65bde2c34eb7d6415dc66689cade714790c0cd2187e1c0a6e21fcc1540959fc2c4939734595ba20c6c53e83f64f303a385a65a433b428621e375032332784d345379c8f06184d1b05f039a016e78ecc8ff0459eb9b9eaaa3c619b7b496b552329a38d01d2d039990f5eea4c1889329714a4af6f1c72b67b941f2974a1e235317792b04d794bf9ab96c110bb03ba961893603bcf218c48ca76d973e81c0243e15ec79fc0d2a197db49a86dcc9c198676600f8ed35d594204838ed5b6444ac4eae6c1e25d3d5e5e35bbabc28581aaf70f9c903b8ef025389e1cdc38187e9b5dc26c22aa4ca766917f8c403d9a1e55b47c21a4b47ba852756a51c07de8b95736a0db016e082183582ae70af8eea843956e00b67436057673b913fcea825b2c5743a77f367177338d2e97e8080f16903a52aea7770e561e3edc92dea4b59b688f1e13
              else
                if c < 2 then
                  0x60cd2f8e4538a2e6d48dcb31cc4d789894e5320072a1ac52445cf592249cebaa2e3c204e3ce90a305513a1f563a55d1f690c90b22ae6b4ec00d4bdb414a9cdd82a8dbbb688b1b8061c0543cb699bcc39da583a07ca0e39a1e9f7b0ab54ea022d8c0d81040033f191bc9f22638acec69e206f047e44113cb70b84d25953f2392f37e4a3a6c2b3e2726116d2d7359f6926979225ce4c2b194ee5f044208017955f9eb734953310e999a4221bcb511c62e781564454aa47b0dd42d62efdd4447c53bdaec713bd151281f2717c515dab0ad698e7c907a5d456b89c0ac048c18f8abc016a5b3a28bc06c0ea4d7431e99b495262d1b1197774a8faefc6fee9be203820a59f522227d478402da0497f3a41e366fb504da1d8c979c1bbefe50a8a3a44ec51715d535c7510637743b10d56aa1b80e9a68225a9d6a64c56bdb309a633233b04c1e2cfaa9
                else
                  0xc96eb66d26ac37848a0588226686fb6f504897944e1599610a48af1d1bed87103b7752e8aa8b9ca82c956b0a79ef7740bdc463db60e8b2fbd2d8188488c2ec00a3769d9b0c9f7a08f0cbb5296c82c745f32f57909191af93ad65c91493be53ce1d00dc899595a5ce80c40be0aecb378c32f2281e6acc01911e8547d719eda237af8d54ced52cc6ea902a829277ac20fa2e7eb3a58e94090e1b0981f6171548a4bdeb5f07254eb9c2e6670570e52be8cdc046262839f0136447b953a908d3956a83947a0a61cb0c96da1a42aa884b7b671aea5894e9d23023b211f1b2475700de2b1229250bc7081af6d4d38459ae6e2f9a4a1ddb5be751f91e59986a4faeea98188c210c1cacf6345590d7654cc4e831fcb08bc03c50d941fb75c93731af7688db4dd7dd2012eb1f3245523074069333777a47536651b660b49901ccf4e415bb5e592d08730
            else
              if c < 5 then
                if c < 4 then
                  0x4aa8b5cd65a65144d874d8726e02bada6f13b264640bc7e83f7ca8c4dd4d3fb0595d468f7de6a610257be46a9167965083b322d965151ccf193862c163248dd8cad33d646d952e79da75bb409a3b12be2971ca5e0abea74f7e9a60b9123c03fa26404620c7f763316fa287e34bc5799cf2d4857470e8c232a0725fccac611907745f11308cf1abec5df0836509ee62a3c95c8f31eb1e035c047c301839154962c2d7df0bce483e311898b96c49dfef2ef10f5b7a17305b82162520aea8d84355b1bc820d6c8998450d8a5973ab47f3b930891fa9e0d7564472e0f2caa9412da07aadd674eb5853113d35d99e1a4b20b78ba24ae44024b96a54cf3bee91f525bf2577e8df3a89a0799ac74b1717723a6736f01a5ec3ba538f1d1c474aa8307a9348f29e61bf2db3666babb7028f977114f08ee4520f19652507bb2ee4a5d345be0429a3c5e49
                else
                  0xe1c977696e25cd8a974138da9590f71d0c069644c9b882d976cd03918083a865ca8f821193b40ef1a6aeaabb99787d1101db6f72110943088c8708d638c86232e9242c8f12add65267868a5c33e9d99b9076fac6252c234e470c8a30413dc0ea92f820295bc091ca838e52f227990f9d92b48ac0702a3aa758b5e47f9ee38400c1c80982172d651a3adc25922d9547467733d7764e2d236e57b2c61a8f9529060aa29c276de50ae21795200b38633dc4d88133f6ba5bfb618aac368b3ae6763c38b6e39dcd1edbc8edcb9aa0f3896b957925f3c7560735c10d75fa729b203aada019ee415b708c81c6060e3b9c0f239f69a58913754c441e6d624dba04617292f7e3783e109366ea36aa941d54ed004cf78331cd69a719b391e1dfa7fa2b49612237b55c8ea28ceacb4fcc14d59d8c7eb129f1397a352de54c272c4279cbd14cefeb4cb266e
              else
                if c < 6 then
                  0x9c4af2308b971904f84f940c321dc2ea451701fa052bce00488bb91ec95811e2736c7c12b35600c8a60bd7bbc23d738daa44a5bbcc18a68e06aaa1d06024eab07e4ae4c78e171e8e6c243a7f8334b958f6246480738cb669439a15abda1533944e17aacf3476850bd2c627eae890c2c383fb0b8d0b05adcc6e60a09059d29482dbb6574c90918f465a891e1701ba21899c2d47bd369773a1f87c75e93b571e964ce4e9b34c49a398d4d9743cf9e2a6b7ac98664800aaa0228f1e8b58a1ce21bc219c6471f35f20dc334f53876c13204af9fc83212855a1548f87438c998c3f3cf7016db4d8cc05b052527aa9053bc33709871974ee1980e66ccb6d347dc8aeae29c9db9662ab1e2c0d7c63dd63e18f425216d1d9b38afba82bb64825bcc77ce7e986c1ac80fb61f2c2973d3721c7ad2e5c1dcd23999f5c4b90828ba739f083b35805f01b30a
                else
                  0x95fe29392f2cee8c28a71ccaf1cd84f32c4a12eb8e8076d13a823826920432b36f731754b2e60c91f6a87c21fc7877634f86ceb5d87501158c88d9b890a1a4979ccb05f229f2e4a8241559c51e19b403407e48158a5b36a90e5df03c798d30a6ab0c013f8774c0fd145627c326188cec76df56bbf90f2de13625c87e99fce438129efd7605ac52ea75500daa8d1708cd8793588d5e728dbd5a174ae01d2554f2644e3e6b246302a9a59ab48545efe5e5d434c01656ff2a973a449641226f426d03a2c13ad7c811d6746ce53384a19d6157c62f7daf25b3b3d41a6ca67d91a989d87a4ec31b5b9c8f33ae5d640ba0b94a78b110cd56483456d69fb95140fbef7d89e2bd450143ae44acedcb769d7bad26ac60bbbbc2f2dc06b58086794b2309eaa133097bb8009f2db0df8b53bf33c0ad91c170e5fb3e2e9a49a86f092427e740001d29218b6
          else
            if b < 2 then
              if c < 3 then
                if c < 1 then
                  0x3bb1b8cbcd97267a2b79f1d769be6886be29bb6398a4d1601c35d61325ccb52532cd99b5331aa28b01d91b76dca139334546e02cd5e2a9e24562e7ac1deca61f9bfa25c8deea734c5b390670923a9b3e047450459eb4974bca74635424de2080c2f38476975e2df960526c63b9feab8bc45bb2ec7b5505c70224e3b84732e8075f8ed0161e9442917c0196e743c34f08925710e959021a3dbacccee4d68ba01743eceb45f5df32d7c72b4806be6d856425dd3e4e6f99dcbb0c78a95679e75d97816d45e64eb85efca4cc4e50125cf7e2992d53108c3a0a9bd23b5a6675862a57d2cdd0748c678525072a8e219ebc7de3bd489525ac9628adaac0754c4312e97f29720d6d960678ae8b14927e5a7253b7761a121fbd8c43ea23dc721e708024b160ba1ed1f0637c99ce39a12c18b8e3e34388218783b6498ed79745ec42a17a84ae8a63f3942
                else
                  if c < 2 then
                    0xae81e9ea21ebcdf2459bc66352ff160a0c011359f2965de543c41cce03ddb39a247411727126dad48b12f3bdcf5dc4699dc6c5ecfa39e2065305439a723265e65c7471c2f605521dce186a5387b4e9838a82ff2b0e883bb14618b6a8d3b4260e3b8a02bcad81ae04bc63c32a0c2450ce32256aa72dadb1d0059d3bceb1093d67601f615eca3e95c56511c0e63581cdac131c4645027810605abd42ac2adc15d72c57af256644d5b174a8aa4406d054eb4a5de6771fb8132af92e5c5354df64e99a96a8348e719a0eb826c3825cfdf24d6824135ee644daca05e7cc1243513c662b04b19e9c8375c947e7a73e0e976a5b341ed1e131669735e49c0a68bf3722294103dd914831149b9893c64ca4d1cfbc57168f2d04a32178fb12a8d9e244160a2cdf2d00bee71b18aaa7571f87a2548d6355790e533c7eb0cf3766830c871666f301163501e
                  else
                    0xb21783c37355c876cacc8bd1104da2ef33abdcca0fd0f896f320e2ee0cd9a384e3013d4bae660bd5f8920788917307112a2e2e76220bb65bf71dd6db368ee2414d0796c3ec51943931907ca523c5a23001a5b3b99453dcbf5c8966cc7325ea73a1d2f6261ac69c6d0f55c1b4b4bb9af10bc25f692e25a77749418ea4bac62e5066a2e476089c133b78fb680d31d9e5fa117cf969f6165daec7f19d591c9c8c360a0344aa78d08aceb8bd67187b267043602e7bf7e86dc8105dd0517b2b2a0b1a30533b2d1397ee65bc759d0361eab71018c2469b9c90f6d42172ca6e7736f3a4075d5559e5228771f8de7453298207a2c870a9ac131e8f68b2ef8c9fdf6ad531aaebb0eeb6eb24b704ba2a4ba7bb5f5a6fc20cf1ce1a2905cd1ff1c70ab406273800ea2f895c30e11048374f92a059eb47443cc42b47c592003524c6b2ac301d1c3077ccca7
              else
                if c < 4 then
                  0x2b0f12c45586d6f522627cb1eace36864097d3644b7571d0d301d9a158871d82f61e3eeadae5038a1ad17182a9b8397cd0d6d01e6d27c86404d0336947a9a121096eb2b6c0e656aa7ddaf1ead3b15e9acc56da73441066bcf2abe778df3913c3243032e2466192ba150b86086a9b6251ac6042301e4c1c6ddccdcde6638a0888b2c332d9f118c79b1884e2e51d6abb841787eba707ba35d425caedd62a108dca7c9f098a543d3c0d1b0d2122b0acb4233c6843b9c7334f5016446add0857ce9c1ea2f0bcc0189c7dca26a0e8e7280e93c8ebced1cdac9c1ac79c1ebf68d9e0f56073ad10be83e8021569e2e25d285d820ad6c51c03342ae9d97b324c175a135da8ee6d95d38ae96f6a8ed50f497a4a89bc53a16db6e2123fb4ce0ed500ed36440a131f567c92ce35d48d9dcb3c473c63647be8ebf4ca23f54d0326859ed29b4c4f62b57b9d2
                else
                  if c < 5 then
                    0xbe49f481298aef82baee0cea6c2839998cc7de83da4bced090abfc15a61f2c0b21c1faf5696a150d67b022c8312ae31a3a91e4568e0d70fa6c07338dae399e9e7953cb279b21ed27d66c9816c6607ba5db752c8c200d2536e85cc3b7d16b85f36794a291d65ded14f5b2139b208e87d67a1b65763bc65e4f2c8b7cbfc53ccd5b8c6b62ba241e4cacd7bc7fa8cd9f64982b7a254968d4d6a9c509071bea490cec20c524f538477f1fa1015869f473d3b72aa952c721859e7065d86031628b4b99d8c75e1822e98a099c58ea44153a763162ef592cc6cd9011634ad076d182dcceab915a0da18f2425e1acad90a14aa752b791720846f88c5a1298818f7e8bcb4328977cbaaa83460d9ed1d33676925c045e728519984ed665326a96a34b91cee794e98ce13acf3fc6c1cf639dac066c08be29d1a9db68338b9d09ef873ab5db98e1b8067c430
                  else
                    0xbc9398595c2db33b5225b18aa05edb35bbda029e28f0ae2c10fb9bbf7c1c090b85ae63afa2a4816f4149809e132a815abdb64b3e0dd66f2d6abc1d762c6d4081539ec310255999a9a0c98742fd355f32edce993bb90b593db2563e9ddbac00b3b6829510086e72b2c7389c54034131e45a19a58b52c296b95ee673c1c19732a233b36a4d26da9c81e5364f27edaa6989862567a76a0d7262d63c1929246c978f61ad45c090ea1ae54b8aecb31ba89f8ee0178038bbc1391e238b77278316bc1f1eabade0c653d0cd7c9adf1255a9a5aed6baab4b61476069bf1ee911054be457077da7eaa514eab5a3c693c8576576faa446dde748dca60d6f1ce0c76eb0b00c25709f3a79e6763a0decf2880e530f0a256f41549cdd4eef47caaef74d2e42f4afba05566a5020f296c2c521ea12f7708b6cc97f1104d35c34edf44c57f1c6cb61c7b2d465a
            else
              if c < 2 then
                if c < 1 then
                  0x1adca126b3aa64e4e05b3ab69868556f1264d239f23057f462c59e1db5032b5e2a09b27859ba694d54b22c5078f0409fa1a965a366f47e8a1a9d02ca9ef5bb7caeb22533e69fa798b121355b095b555229953ccc72ba27f1d9edbab8100f056d801818b249c896b7357763a00c1434249ecb52af0a8ea9a3332d97c04d417f82843d3b9d52b4c5b4edad540c01654680bf51247a55018bba323850903589fad823c3a32360b80695683a0a8a72d8ba32a623528e82cebb160130812bf7da7c4f418815ba5a1780cef81522baa24d930651c69f78d1207b23f0c052f22c31f1c0e6265f20216d5258e4044a6dc8b6bd25a45a9be2791aa4eb29dd58e525b695955d894477e0b633494fcdc7dc88f860cbb3e2b6079ed8deb3cb52dd86c47cb7812a96730ed0863a49ec94242f328bda6ceb3b618076842e315e302258ea3322090b2782d3652
                else
                  0x490944c541743cc413a270a5f1338c0c7b131db53c5255a01eb96c9507ab50d5f3648245370d5b7db671f36cd5e699c7a728b344da1c7e99316262b131265716c8df414cb791c88cc49bee2936b282da25ade0f4522cb571e41d8fc2c14fa3d0e9bbdb3e5829a78058a780c17e8116e389a0820beab428daed106a3cdf1d6cad3b460725765b08b18bd09e4be2465630ac0cccbaecebeae4c161516bc4ae5710f6c269ccf10c56460df15be15162aa15c338fbb0af97f4a0907abcfdd9b9108924d60538645235382e0b02d54cdbaa764c4c48dbea8e1a0e21e52dc40e1ec2ad0f4a84559189193c8656203d963e1e825d058842eefb899d0cdc2dd2ac7a2fdf152f8872d919e3ed3ef40e618b340b1859dcbd1b0194555e5c5d3bc1c80019c0507b332e83d99b0b2482deb862e0b8eba3c4bcb138728d5e94b811ee6a23564b4108b661824
              else
                if c < 3 then
                  0xe9a89978274daced537213521aad87634417df63d215cf277caa0ad0418ee3b6b3f28c03499b22c98d4b842a958c988be7b1c9c6619982adf8d7b911b2e07478ad1d96c14df073187832ece0a0e0bca6e7c1da8b16f25e6339fb7c308257637296bef296f16a64fb76650b520539c44304627e9eab3a72557710a505f2685a524ff3458640e4e61dca8255cece58db531c5b42eb88269247e09ee39f5f3c5e02a495bead20ea5d3339aeaca66c53aac05f77213c98cb57cd0cb64f5d3b409255d0f7fb8e93f2516440f349378d5198c0b216d5a8eaa499139e037282503346af048b1d369973f68c358468654abf0b92016a4ff0ceeef209e92f2410e16a65ab6cea8b920c8b982d3e80eb15351c8e746c980758cb6d1920bac5a17df1aec8d710b4c19f852e6080f542eed864998b95d29c199849e8aa4a949c46e87bdc12ad5a9d90476c1
                else
                  if c < 4 then
                    0x12c7b67496868713eae6211a75c5a4d0cb2f8b10b7ecd6424aa2aca904f7ab7299a911a17d1bb696aef1cf2754f2a30bcdfbc0dbc6568099099848235c7ab9764de8c9ed43dba0f741399a5465e2e62b5e418860ab212c590cf614f1c903a1d7db6e5e1cd485074e0da25156a52e24b695c248fb233822a65d8d8b4463696a34717b07675e13833ee3eda6f1773e308f2e6113b42f2147421a4eabed1d5154b57b198c007875a4b252957242158b49e9766b5cb68b5eaaaec0b86555e3bf36abd29f242ebd2117bd5895cbe85401422b4073d873d46ba664d01b40444dd19d4977df2dc6da56e1499abb81e0ec0d158d561d2d0a28c09000c50cca63ed4667900de13927636915bc050ad871983a363e67a4aa5a0bba8ca93d5b6d6db76d762a6e874accc587de03c1aac5dae51ef6f2ea4d49d942d4429d224cc6097cdb680bd07e5a6c2f2
                  else
                    0x66f8ee25ecac959061cd412512214cb72a845879a660a6675610f74cc2b1aa0065436f3b123dd92cc2665c53065db50e7e072c21a83b8e2d12bf12cf31abfb255606da3b6af112e9e5178936b198624a1f491823a8586c8331bc752a4c0979b2c7caf509bee59846dfde298c5e12ab2fa75931be1fe346016ede6550bcb2a61cd060ae727146df9578517ed5a0db084a632aa6dd6bb788007c375edaeee63616ed14cf0c063f95cbadd40583b35a874414cee13648ab70efac99e6fa53af7f2ec9d5137e529abaabac01aef134d83a7371f2376a2502f52bc8da69a11a2e548f1122213cf3155ddf87f86070b9ac157863ca9f2917b11b23e070613a7a47d61af54c140aad9912ace190f04cc95a50475092c40881d73a1d09694dcd47dcb5c18133c06acf3465a370a515784ab2e531fb49bcb5b4d81b6018bc91c2160f2cab83657d87566
        else
          if b < 5 then
            if b < 4 then
              if c < 2 then
                if c < 1 then
                  0x525badb18daddba4727940c0b348d32ad30f4f94604cf89f70f8266d27db9701807aa884ba13c6c62552e576851f333200f6c9deac5527181c3987aceb96986c5392d88d2a6db4a37095f052778b6dc4b2d8d54c344ca8835149ce8053a859c57943d9668b387c02188f4e8f74ab3458bb38c9600c304e05b89347bcc9f1c56abb29f0b670acc76c695fcf28d289eee99c96d994aa1f19e12a6e0cd56da30d6c3cf71188e1e0884b90e74574bd056af692792bc427c753c8908fc691afe934e4efb8ca88af39bf98aa1089a8a7b886b06def0227b4c062b497ad1c0753aba8a418ec63c5272a169b4d2325b7a81eb1129ad882d9c893814c059e13e99dbc61dcd240195a09ee4cd51ca9bad6cb110f345376e16b529b8a51f211bb1cdd807bb23c833be7038591be39b9693bd5dc11f15c3c089d8a1165301180f51e54132b78333db466c76
                else
                  0x277f1388d201c261f5c4a076c53e8c2466d5daf0c1a0e94ed6108adf76865a47ed8c14c2ced48a20c90b86eef9a38a7c68e1ddbc3866088eddd97519ac498fcadeec672eb1ce05cdef875e0847cb1f80d09a8880cf2dc55a1aa37434a065bdfc797e87f114d08745cecd1ef4981826b33cfc669b23561ba966256886bbe99669cd06dd74da09e09a39027fa58aae7547aac0cc511c934623b936f7bad7c5bb9439ca9b46b19b642f8093acdb976414f0d8efca376cadace9958382b2b7d93b9f0f6ace7e96004144866df9c05ba9c58c4bde74ec68626986a8ef22a288b325a6ca5e8822847b5c98a9fcd068987721cb12350f330b43ca97a19af8c2adc6bbb970ccc30cb92894ea1c522643151940c36214ed21326a79660277b6ad1c054c4f77ad9cc1572a3b0008572081001ee89e3b9e74404e49b2b8537aad3a1b52183cedc62ab3eec
              else
                if c < 3 then
                  0xda218585091c2db6f6c57d8d6e82d07267a7908494f8ad0976180f0c9d9de5e334b6d152444cb499967a9c89e2d8c2559180c21bdf87e579166e34390db27c46574136ab52dc94fedb456754e9b31beeb001bb3823098bac8acd6e0011a257c434b82403eb7964d47378872810538df90e037891788369155fb39bd3355ac05128d7f1725c8dfc6b337d375dd70b9d486eb64772113cd4e0c6484344cd184b9f1de0bbb8a3308d47688b356014a3f6bb76d18cd0a62cc4197ac98fe87b69099bb3582d59f1b16ac63304e6c722202734f3945f349edc53955c4416a36f0315ec2b094fb35e22c1672b0a33b07764bf4f224cc5fb102e9828d1fb42c13bcdabd414b34fa8c902d8f4567c2a161bb7f21adc8812ac489805a0791e01b1922131dc3bc09c93cc4ce60298d02cf475495846996b12e190884368a7e4a5f42942c28cb3844a0b9b
                else
                  0x909269498b821db303e781242c83cc406c6656edadac59904dc69d48581c4e11395f4a7c6f501edefd9c37c883d9f3c9af336bbb3608726de3944826ee216aa33dbba270db740843179760cde15c0b1b00c61b65220b1c376c96e9360d793a239405751f934e3cef2a0a221ded6a57c2a4df7d3da16d191330f5e94df43c93ca6f9185ad650cf77de9cf8dcf212c7659c07810d694f0dcd8dca8b01e6d256bc29b079dd7c7576cf80431f21e9dc7b2b20382e7a5e108488645ac38510505f96f9c8721e4d453268dd425a56f577c71ab21f1268a3c4debd66eecf17c6500a870518ddc95aefee77cb497ab73ab8924996c238279b8a82029671ec10c441ee2084c8cdcdcf821a352b4cc17e904d1137b42ba8dec5854200ee9577e4c448f9aca16f5ba21a7a2645adade5040e58196214cf59f19719238711d7b4134a3535bc72f5291437ec
            else
              if c < 1 then
                0x5aed1c7ac537a5fe314e39aceb20c95a2604d4be939f8b2be9e68e1b8e0c0a49a341866a1d005695554d9794a4516b90662a50160d644ecbeaa97044679d6f009d42c57872235d7cc92af8c24c8b79cf229c6996558227c1dc620e67d58989eacc36f7cf367972fa1371449c82cec83aecf9939d413f8dc3496925691915068ac50a296d2371b41e73e36b4b99f2d9f7a10d026eb6db6f9c38357b06d77c025e5bb10c5e4de1548392cce603c40652a9b66b0064367091cf91226cc2613e67750710685680d1670e22b072d05d4ee9f04970cc43c21f760c319099b559600652243ec5c33741994f6d59208f0924ed48b6759789858889202ba3b491f02d028426cc2c19624c3e4312abad7c004dccfa983e3ed4454b61129e48ea7a6ba8f1f7251884edbbe08a739d189957bcac475a44cde55a3c1d5a6feea84b98de201ee3244dd9142fa
              else
                if c < 2 then
                  0x75f6ac3d5cd3a2495310518ddd61349145113ddc55e382b632b5ef21d741a2851cbf7ab9b071367f39f022c680e637655874a87095590e17411fa9af0caf3342947225b94b9cfa295a146d952509d8e6f7ead4f512e18e352e32a8e3a088d339432507cafa2a498d31367eef3aea018985f285c0e1739380714cf421fc6bd5c673b4af1346dcfa80718aaa3d20bc9d54961c2a7353c1888b06b8a2ed7319740f658d8aa04682f0513b2898ac58b95414d221971a60c32dca65f56c7388877ec02504fb0b3c110248e0ed09532e429312d864839e71d891736e3d00385b101c25b3ca33030a36f332f61bda5be0f09ad77b0c3a5ca18a88366816acc34c57a5f01d0826b61f639bd48f92699ceda7aa463cb5990836929af0551d3cc3ea40be2c429ea777b72c81fb28dc6350329bc8b109e06c8ab98b128bc138428362f8af5a36c1ce66a8a
                else
                  0x339c9f8dc2a124e9f90a61819c44e31135c0a5096d178cb72687c1704591d09e0e0a2c238e1349813df9b3837762a734481269763f064af8029916ec634d8f8facf81ef81c3a992b68976ca9e6e996b28a669e33e52c89a83a91652bac3c8ca373b196af6b01811815a8eb6b0055a9171a2542d52daecef0e5d0af8613550f4eb5ab5ed37ac6e82e73e292895224ce6ee32f376f453037a49a433dd0c4e34d7a46141224e3bb670b9009b4ae7d9be88a2ede3a0da8e0dc52f616b311abdde814c3117a959af8eaddb31db5a7145c8a3b56e1e6ce432b042796ed8309f784a0240ff1c0307a6bc00c139991c429629e836a69fb5e347924026fe50253bb095a4fbe9f9d476da0a0c87de3a70a96b0debda82ad6f44d1b154baa1bb145a83205eb34c697859e358389b729481d58088fdc58b2b1e428580cd1ed0127ba052c188be1950bece82
          else
            if b < 6 then
              if c < 1 then
                0x8158084e1e332e32ddcfa807d07e31c32b6421ae137af8a96cc6d3578d3b54d5b8263c4568a56edab225b30734950892764806ce6c1072bcd2b3b59f8f7a30396e0c8a0af828b86210deaa1fce589504b9cc202715068c6670deee8d153144d33a61744ca4732f7bb406e0080eb029dbb82480ff2a7dad9a7aaecc85ba26a1f9fb4047574dd84ba44bf7b47ec987bb378e257c2027a22e7d0f84648e498ca34536124a9922f23d0adae248a9369dc9b9283cb2108cf7d68a894be49088dcb2dd8099d5637c3459e0f60526e8ec25e0773159124bf74fc62c03c19b4561c57db946e5480961f64ed5b5e8490415ae46a5ed9399294f243d6c55c820940a4baabb2e5b17ca2d429ec03e6118c70e557dc30990ab09bad9ea8ca86697049d7f552354d9a781b940c0575eb57e17382d8bef52848989a64d393488e4b890ddfa154d036279db3a9
              else
                0xe4292c6b2066e779bcd0c17a4980967072f73f6ec561c385ab6787aca9af5fad87031477e08a8ae1b1c73cc0d2af11474e7460e49510050beea914d919824a08253b5b76f7694ce6909da9148193f30dd222aa7b08d2101b2de5665c5c017c43c1486c7026e2378a5180a0584b1944e0ccba813683f0e32455665babc53c5f84cf2b172142c37512aa956e6b0b2d8e9986792c056794e2d168c2c9269250ce4c173b6a79d5864193da4222e3b23c36d2bae5cc2ed248d6d4b515ef85428285c97605a9094cb0799ec7b04bc7708033e379888e9a6235de9d9acdd28f5741151585c9a10b25a66b19edd782d9d16012ce315a85e25e82de6d4291428c2b13c016bd164e1f0f0d531d8c06686ae1ee693d56148e0a285ac3d3262c35431700b08464c7db47b0b13d2d4e67665c9c69aa4deae446a25f8385ce6686a9b8cb63a349cbd8ba3560c
            else
              0xa28b75d68075d0d40d4a668998d072c4e7316ab04d9a79d7d0aacd6cc14c6bbc42023896e04e880e7257281164943e08490a2334280af36dbaead2470556882e9e07ba49b056fbb19fb7c8f16521249cb95cdcd9a1a8894f456d6e1ec685de065048252fbe876b72d9cc5c848a0177e25870cc797a2d7b723634743523472cf05552369465566bb2fe959245b7dfa937db81f782a3d316f431677201b0f9466f8036e6ba2aa6aafb666e55c17498c9d5b50657177cfe82771ded4f20e4713135aa7b38bfc0c968d13a45a2b23004512520597373ca9095f40044cf6dfc325a3e9b14953230be7b7041879c4bd52ce97581c51d14161e88e811ab4190626928563b51f1ae68a22debdbab51eb9738e6558a89265a6f8342e1d1f37872c8657ad274e844ca6acf594dadcab876daade7b915f16350c9c0f6cfad557cf1d216398441d4d1912b2
      else
        if a < 22 then
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x182c4e5dbba169dbb969d3e9c292eba893c927490015a7418549e1e28267210cfb143db249c9c6634b7b536297091a22097dd63c31b43a024e972d3ac294b87dc446d249548efdbc6405785fa6115396330abaddd90cdc0476986a08463a47de19c9e9beaa933c9a10578ad020362674c491536d7b237d97ca128ce34d4addbdea13b964012a6dc8525992c4bb704ad1c71134c9d7dbede7261633ac323604dabe77d4ec5e606a4c4679103da35200754914482b710d38ba3ddc670e75ce606221d38763245c2e935c583154f1ae454f34cd1ba7008231cb8e3480ea55b2a57e41059caca5fbceb06d1986bb0dd551c659f7a0c04adf394f39875d95c2dcf416e36d9a426db942d6b20985a4ce035d90f10121566427379415737dc7cd0ad1c6ad92cb7c19ba5e8dc91d9a3bc010b0cad5ede26d417bb7fc50e09d43b77c1231f2652502d94
                else
                  if c < 2 then
                    0xd9ccc80dd2db46b04f7ec7f4a90a559c328bcd35b17f43c84a99c8a50656c960110b83d7dd675f27cb2aa1daaaee4d0b3578de525b67c8ad69cd19a177ba89d171a9cd7a78dbb2f842c60bbb7481488dabcae010a853f834abf81122803cbd4ba6ebed7f8ace73b78387ce15740eb8d857f575ca8ebedd34e0b2177f5c990e6d6b67a3200f42eee397c1654e10d729b4db5d79c91ba09574f24e8b4f46436b155960138185cf766f2d372a44b8e7036d75649ec2f277884026fa5afc5dc9f01f852b8dcec48644c3ce3a5701119707e1adf34b2cb89fc5495774508310e65ebd6398fdba780a81ba979eb1c29f7f9ce30f5bb4ab9c197eadbbde99de9447b0656b5de2c9e3a1523128626b474b68cd8ea90f62b314b26c47a2c925ee677cd1de42ca175a667559c53af00d2b829d161b205be6ce075c713a73ccfb262e5151b79a8d01ca566
                  else
                    0x12f9025f5ec09a5730ef15679b5d00345b185b935ecb52d971284348507174f46b45033acb494da1b91bab4660807f314a0a32910a1b29fa17eb2ced619b03e671205716223a9aec0777155400035f5255b387eb2509debaf73c16bbd52917e5f281a003047a96db55e2341a17ca5feb144e0fb0e683401d4a371955b3f9b924e3974d6b9e5777b5fb50e689a4640631102a046a644f897a2beb108f6e4bfaedcb3a9eba28b462291c25a42b3f2d0672243ea1a846aad9020bd860c559412d659ee6c56636ecb29502ae6dad8c536c0d94033dc997beb95146c4a9aa081784f150d20817aa134299e01276181de452eae584c17f4a455a145c39663bcdde75ce3615dd706f69dade93c4b2ca4668566007200eb2a46a8902deb8131bcea6e9ade1362aa648057d8cc5cfa9200d38608b4a63b077eb3856636b652e05023086ea40bf9451585
              else
                if c < 4 then
                  0x5c679ea35c4d019e8ae0d014ad1224cd769d95f12b699b9af29c21b64a4aa9c638b7392199a4f12996b79b3ac8bd06474b8174547a37ae856a3f4d6ba2d8a285a6f4f31a22903b83d9552ab01befa32292d65913a2fe0f0c90a8d0fbca03226b9b2b2abfb57bd685c0c96a463124b9e2f3c71d72d6db2f1c9049ca81bbb054616617847665571ea04cf4c31892899a4378af267721094bcd6d1878af5e4ed6c23bdf1bb152f1f9aa4c3539c9af000046805095f2f2ee0e9e6592ed92dbae712ee6a19cb24ec009646b8f683239c4e6e6d047de9c774ba485c3c09054bad76e2ee684ed6ec51ec703097829af1c3c6daa5fa125dae5839a5610c94154e72b329fb2700f88ebd62e39533b4526121eaa8a910e27ef07b493383ab42801d67980e062ae834f75c48787b3ecab27f323b5588cb129345e4b9ba22774c7638916558889392e1a5b9
                else
                  if c < 5 then
                    0x4e9d4ce32302dd1f0b60c1245e9bf89556b64632c941b69dd95c2dc1f2201e9d5ce6d52b000051235b8c70d16c4e67f60edaeeeea50e33286154100ac61df882ebc62993318788d8a7566d86fd07f16445773937b6869f6700f92c2d2e0e46385421787d38c9350235a5ecc7ce524a1ad891cb1e59d21735ab559fdc40a24b26898a03c761de34978c5299725798031613cdd5eaae69d9abaa6fb6bb7256105f5c3370a97765849c3bbdd29a48117c71205f38dfa9f8ef7922134d65463088574ca2a91c5c2c0b2505c69ec6d57ef0baf9c0aa5d729cecea1ae9e32db130eb2ab2a91dc37c8c470b7ca0d0d272b28619b498f356a7f47893fc663838602c25314e2fa782d77b580d7b49c8aac9f3a315c0bd7bae70d1fa29b9335fad3922fdd4bebabac96478b7b08b77af28ac9476a34cf460bb9c2902e4de7416737eea1c66f556b30428d
                  else
                    0xaaba0ade0ba50efde8a96214345c6a5da1766d33640b72311f7e55a5f5c1e3bac853a9e3bb5c242253154ec895d109c264b9819ef5412a4e861756d0bddc87aece0981f2a7053c822c9272b101c5bb0baf98c12d622d85f2e3f76df9c9986a68e2de75c870c48a5ba6bda7092d22018dcd1317adcc0e215c692c6cbb976c3b565aaf6f3b9f301013812ac6071a6f4eac3c1718c4040439985b2a1988e4dcb43190a714c166e64a06161ab91980b07561c54e70cab486ea45f7e90f411b1b9413a201ed620c90b6c94f24ad7c0f2e789e33cc4b4464558c000e03aa6049455f13640dd6614c5c386ea6c8ae1d6bd1e745a9aa4daa0376e40286680e6d270d46c06eb95ca99201ac91ad28c2f27c9bb43879e1c42b6d97d06da02217b46d0ab02ad987bc8510da5c0396d5fc6e61cd457b0d8ec3bcef90f25a310d22e1c8aca2ff09843a5de17
            else
              if b < 2 then
                if c < 2 then
                  if c < 1 then
                    0x8b75cc80c4a0603eb40d5de519243851e1b10d224cac7a5d32d7e88951738bba9502495c663488a204c73d092b61cded6778fc8ecb38029b68db558bdc43d287817bc85d1a1b61af75ce380728713ec3a71d0753995a4898e3a4a3a2216241c92cd1dbd492c80287dfa04174e55da51f4ea969823228b00eb80520de011fc7c9b18316ba0ab5baef51adc62c18ac467494424d1d9abcadecd0dfbce7c9bac706669727750fcf8ad829631f14e541ef8c99a932139736b058ab9ed9060e52abb4c567d73dd051429c101b405cb4d2a1ca9beb37c37645d01ebf27c5383e9040b7897ac428d162dd1e436488713bc433caceb5604395271322a644f18e6760099942352a8d41b5a7fb52a3aa1471a1afbdbb8df70e777511cd21f57e80ab9f2357ba0d1b1def1d920d122084dd016da520fca0a2c7b39ba058d74025cb50a1c7bcc80a6f31cb5
                  else
                    0x34ea96c2d1a124db5889654bd423ef08ebc0d6beb21fa4d8586c500dc88548b291ec1d04f07bd56b5d78b9b1a3ddf8bb09f424a24c87837e4b9c9c720db42d0d8a2a039d99a6995e79ef023e1f0dabab44558452bf97707568656ce21b264e34dc1c302ddc2577b376a2781a13665acaac0c4f36fbb2eb7b025a37edd84bbe68bc744573726a1c749b12e0b2ad785bf23ee772f2a00316a04a6f907a38d421c544d450b01c6020dc4dbd7528b009c9f846e278ec28e980f1dd13cae8b915e9d040fef6802aac28d3688416e00d3ccc21e1d29ad2d7048b6ca2eeee35683286cdc70bb4004ee26fc812ea307a31969dc33424c9146659550b9a1e3799d49e3671beab2b6badd93cb77f5e03aecbf6dd71c26f36ae9b8deff36e7c59274fe32c618c3e79b766daf303c159d4a86719645ad26bed58faa80d37eb59858254b22e936a23886653c
                else
                  if c < 3 then
                    0xa488b28e7fcaf1e610323652928123c88a0a292097b3c299767b3555d33ddf91149b4704e3524427017b560f4d8e42b82896417772bdc14d4086de7a3546ad942554086d501397299e614bae4086c496f8b741b226659461c062ee9dc3ba0b6d7642bd7832fd5aa892651a64b1ada93c843b0baea94a37201496140a91e7af674c2a59feb002a7dcb81e5be0de5a1452090280d3bb57344c4243dcb9329b5dab1139268780eea31751915df29466a8f3b791df48e8f11daa31aec655ea2fea645b4ec13c867bea742531c301e6cc488286bd490705732dcce11eb0011c06740cff14b8b7de526bcaeb3875dd6b2643806b31705838c51947036508cb0da0b62fa95a670eca5d8ed30c4128509f996064b2a9543a8d75bd618d9b75376c4c8411834e9a4b91e5741ecdde88f735651e6e29140ea463844c08b85f895c5870f27183c7f32078
                  else
                    if c < 4 then
                      0x98cb5957ab3cb6eec1417a9a6b16e1cf5f03dad46da4eb1eac309b0da700a6052d862af29161a92cf0b625c46648ab307d56a8d16c894b1f2ff23ad3cdf539e90ecbc4434e125ce0ba7cc48e05c1ab72a5ae26925d6bf18d18037f4d375a897929d8e9e8ad7080e60196a08f1193278c09774363d0261be4c001322a3c73a6a3ac7474c350e8a73d6c1213ba468536e3cf333683641e45152d57b347971c2f119dc62e93e74b37980625d1c0e5fc9cbd88a94b8c2026b4c928a6e53ba9703dee5669a9d6f745e09ec200b0daa14606e0c19f7b44ae18718bcd86239191ef7033d3a63d2602e63a8f62abeee3d1e0340cf11f1fbd332132d574e07d5024e85fada9db797f33007b35429632862ab9ade5f134ba2bb6684ee5d70ad18d5555802534195e6e6d24be7199f15c5ce11ecb0b960ac79e85b5b498edda2770106d9bbe2dda8ea0765
                    else
                      0x5a619210e3afb490c3230ed7a891eb9a930cc2d0e0429f2e14203ac15cc13a9b0c336082ce97ae1f1938cdd6256ec15a98b9d8886d9b842c6a59d1f400ac6b1fb9935f7a9d0aeac9d4ca6d8a04f91db44fa09a1354e8d0e547939b5a325425c81e82464cb8526349dee5b66a0ce16c4628d1d8a206ab27ed011889f0a0dabedd559d4ce0bb48715f36fad11a7b5f10d54b1eb421c47b6524010453f0015688edc6f003712746292eeee11b0c30cdcd416295d36d38d960e0e661ac5ed980b84a211e2ece8537427bb434f6f7503983051aaf4174b50fbd0a54a5e698fcbc60e9f6c3c9eb4f49998aa5db148e0e1b34ec1ac2d40a06e006ec3a707ed1aaf297b579deea88c1e4de1fb770fb9c1c5bc453eac0724d8f560c5c2c1270acc975da8da7ce42817a8432303185c68d88022ad35091bfa224379cc0a30239d915a5861d9f42969e049
              else
                if c < 2 then
                  if c < 1 then
                    0x1e3e5996fb77036dd64359c5b5e7e1c2cd8628f90d95476c04aaadb532e562faf48d4769006c964679af764b71bfcc93a4536e95cc7214e915dc964912666b406b3138f43bd8d238ce23a59b45489f99490b57940a7801467dfb6128cdf208db885cd9592bb8b57cc67e90e241b9ba679bc2453e2911e2474c2cf1e0dee6c804b3a835731b0645569ec891b0cec90b4a073771076e25114857ee920530199954add72a8e1ac706fba7522cf2048744646974fab64d70c92aa43ce9c9f508a7217337aa4d62a7e878f2a323c591f0d2e0d5d06c8d896995e00836641eaf1e44544b1889398af587e6338a236ba874b6104c45eb56393539141514b57373c4d0d4bd67aa33a487a85e905633e0f0b3a0c04798b5de270ead2a5d316c0033e243650c4ce7d641cc2a4ca16c9782c7355f6398014b66dfd9eaf6e5ab9e24a29106696b212b8f2a4
                  else
                    0x99cb483aee335d5a897b9b089cd222a8f643790590e9faed74e7b9af9aa93d1b9883630b303565814badb5c305d48278cd6c337cb08490ab933b26308f75aa177a3b64535e95e28340f287e26e5172a0b3d20c24448018093dd6083e760c62c38d766c39121e9f368e2985f69cd9455380873aa9b22debabf04855eedce73c7cb7a264638dd8e2f2f64803031847a2dd249a61675a98de35fa2a6f235dd5171c33233f4261b192f3dc6c524ef69090fa033372b82a23d9335a52eab90a5c4aa1a726472e4023cd16df12321a931d24248630a854914a339d3744c5b059fb42b5ae949ddff2f51c4c2784b8fb1fd6e4366ae926b7a4ed17324652dd9fd595fc5481f6cb535b0d98d423a6532e947be80551bb8671b3b6a9dc221e5146d6ec68db089ca3e1670de0a6ca92459ac1a3543dea6f5d85b1e0e13aae5512dc392e0884eb8077a6700
                else
                  if c < 3 then
                    0xce8363d14876f1bf0f59ba8d04d75f49855fbb907c1451f368f5b2b60bdcc51e574ef309de0318cf6e7beca6fa5a35718cb3d81f91184891885d8b0e9c6849a16d345751a3d496b556948bc1538bd465d53b54a50bbed7c781cc033b5199daceac66cd10db0c1ca2baa9b8963823df05732ccbc2d7acaa0824d9e364b0a08c92b35c10e96ecc030fac795c2da1a13d0c54ca8ca4bdb797b56a031779eeb17586c49b1e6648704b6a6345fb9babb476fe6a8d030bd3a4a93d3471baf9830bb9faad0b3660d0725642fb3046a69a2d44925a3cea6568ba61068e729b5dcb9cec29954d399299fded6110249e7c98b6d6f16e5bd795da2dd0cb4b7653d0d072c8e610449482b36b1e4cb691b346de7b7e7b83ef7def336b25a7a1c4684b671d3746d506b1f1321be8fb11166d9a151520dea46066e329c14214755bb6a16eaf231dee40c68a000
                  else
                    0xbeeed093cd79d122f83653f534173b61dab005e190efa5d2f113b3a5f89595df26ba58d5676e9fee2d663940177c1eef95841c11782f79121372c3af8ac642494878cd8092003e928d86718141aa6ada5d17b7dbad5c2804eb41a98a96c797cfaa01950b77d2be69afbc6a8e921ac492d0ea378955bcfe4086a7237aa4476467435bc10b5c44c4e7b2d2bfa1adf327a91b5643d3ab5add33cb498aafb9a9e8b4f4d70add882fc2738a20669afef8984bfa81e29a6551dc45a736e2999d1a84563f2d562f572b5cbb87b501e02c2bb6b1c5174ab00d2c1be37ba334ecc640866e9f3284538120278213832cd2e7ec65771c77aba73dcbaa5427224b595cf4bbf0925c8b7d264469696623cc11f1672748cca91df146e28dd80f15b1d896ad8c0e4454c5373ed5c864cd3b613b55a2b452b081992556e0abac8f15ca82b81794ea248c0b1bb1b
          else
            if b < 4 then
              if c < 1 then
                0xc134334f311e85649c6f99a3ddacb70d3b0489e08d23bc8498a99af119b34a25a362d602d270e0865c443517b64a69d4c91125764eb25c803771b460c72955d0d7c57b1db4429a6175c9696a164e045bd1b92775cb384765ca129504a6def2f31c289be225975a0ac6d48e79c069a3ed08eead3d84310c84b8f78cdc1c18b81a5fa95178c49eb7ed64237c4467e6fbc940310e8a3798b0c97900f0390767b3757a9b2da0e9a55d57cfb9b99f353a0f492a908af895fda0db4ae2efaae795a5ec7edb373f97758b508b00d0d6e4d955942a7378160d3ce72ed672e9dfc3528f8bcd9d0c0aa1230c96208b6ac0efc6f87c4af565b5c7043597d85c0eae129efb729cd67ce2af80dc181b80ddbb8da10b8d83c3082cc79335ddbc033a8c299c2ca24ec1449c950ce7ccb119336e097bb41f17f07478f4b69a5d0d51e24354ede358e52b36ef127
              else
                if c < 2 then
                  0x40e80762a69eaa5cfc55e666833a31637444bd1ab321c50ec16be576c6827130d6368a6b3f202da15911da035989586e855cb974632b159092a9badbc2dd9969abc430fb2e49a4e39e2318c97d17e92a059955ae62e408b1589f8182bb29dedb9b060e00931d2ee041d49739da8827b4ea0d38804e1cfbc518da0a69d4657c1aa32c27af4da49fe182a708433aad1bd0d9be69039216da349685ac38050b50500642b16523e548d872ee4059b9b0bbc893aa182e1911d04cb9d86b926f8cd8b635722244921d1c1d116e4597db36a3e00ae5d6cda5779b0fa443305faec5365e186e75c319055d2c49e8ef00971de542717cd74ed6c8a4b2b87c5ab348d6a8002e84262b421146bc3e8176ca61d0011419186d25bcfdb632e871726df8db2cd87d055bc9e940e78067a371494636c3e19067ad086b818013b9849518de6c5f6725eaca22678
                else
                  0xcebca5d988160e40929ce4075f2e4a31f0f067527754f7d299341dd3389b17ace04f80ef70a519a2eee2c1cc053f6a298fb9383621797864e86fce456242a68ab40f506d70c74e0038589127b07201980beb225f6051b1452bc71325090768d74ada6255f749a319022d04723827f1a1a8b476de18d9e9ddbd684dd9609c680cb9b9a1c078c6a278a3395dce07837af2e8e89bb8a2d4e244c9f2ece7bb54f07ce491db0c8c15bb6e3311e766c90aa172bb8f840a51ba0b4e83100c8b6bf1ea01ad5c8b8287f7df2b2e56c0c84a902c6b594e1d4943590e3340140ea0d6af8a25921584dca4c2c77de119c58f3668db0d890d679563456a83cc9ec78dcf159be4ca3135a2a92a01562d79b62e2d9d24352db1feee6ef2ceceb7210134d2d5f0d43402eec87ec303729e1159ce8274263674c7a7b069edeafa2bc2a779b0fb807ee23388192a2
            else
              if b < 5 then
                if c < 1 then
                  0x388523881a13158bd63e0cbc239a437dc7810518e35186c4ba0eaf2e8994a16c18c60d0556c7182ca9942c4b4c95dee2b8a3a341641b2e47b7bd08523f295d1a8b1603286a587e460a7c112a991161d19de0ee70589344c8b8d209a11906de47c06983e1aeb7811bf3de620aeaf1403a8536094d4fa0c9a6ea91089e217b370c4d54854287c04b1003116253114658317a461c79354294aaf5b2a68351f6a4f26d62edfb194800b977cc8a87a26d94edb20d604d54f1060943c9861b326000b49072ba0dec4d2ccae3465248306e58da84b2ae316a44d78312aec07ac1db34881c6510c5dd8973ba1672b12608a08035972c7b6c9b0280cd65642002a640362e33f4ec560a8b196262d648735b53ec21baa83d870f2d0144f55ede952578a1f174b3d0aeb76e7f098416d19e1ac30620846e3893ec0e0ce0b25b2654075f4873a9c0be9c1ab
                else
                  0xaea67166834466ae9b056df37e3744aef3ce78d9f0190e7976085da9556d10382c632bdc4f4eaf2a293be9a569c2e0d02df61942d1f062f1f524775a7f3f109c2d04e1b8a45d6a1697a9a1d4cd020637b18c90d49d995668874aa708ced1b0a39b00988d46684a5030db92ea1b6cda41b792f1d3d2c4d6b53cf125e11c5b1d1aedf1a934aa02e0d0d4ebecdc3c43636a6450cf668ad9aeed6bf12d724722f3c2977876e4c00345da31719406b413605deb3106a34dd13b376e25c55da67a4f0d7ef16f13038b7b52e5434eb6cae87400a2b9f0bc152723cbcf540148184c00ebe346dad990ddf2402f0169f244ba271f9e209f9613e120deb55d6bcb5b0d8149572a997a4447395a6f0a062df4dfc563e51ec35685b55975737b7df990b532ad4f441b1e92a994d064248bb17a420a574a9485f8aae4acb8db1c2c5f97da56f076de22d2a8f
              else
                0x62c2954a38353b27cab888345159e608aeb1dc2236e2c87a8e6f0f2316eb535ba31fb81b40e53cd1a75f0c72078dcd6715962456fe93bda40d401bf2ab007b2386c91467cbd2e3fb453a65a78429b24e454b8d2ce9bf2a323c03cc61729778d6baadca9e341ce3210fa871f0225b4140d7c67251706b00cda33386c25dc0c50a8de8475476d7f265ce8ee08b0b81dd2ee663236e52587f9e24e8232506104ecebc7a16ded42d2a4a31a8a7320b344c8c134635752246f045c67a1f9df16123ab47c6805f2e4292fc686e5227a8467aad5af0cc1b5b32a4e1da081d277f3c85fb6de0d3a035f4da4a7c9e68382f07b3a8f1a067956006b8802a240afbab4486adf0c9608408846b2d1d0b072a46bb19e3c65913308a88dbbe166d8285ca6617a2789052f3c8526d66b6ab6322b62f24739a9d117244b3791a3fb62cae4f14de0cd09f852ef1e
        else
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x2f85269401b81607b71779d2377c1f5f630c69b14c627e9ea2d701ec4db0b78330bcbf04eb2c1ea4b2e8e2f6ad8696d54b6e091f762566aa2c04a371817e8e7027956df8df446a29620bd0b93b23646bac310d78b884230480b11aee26a43526bcb51b05788aae32a34060df4e6477c0e891e06d8133344b62c54c904c46d844c91fae161b060cb0e6daed2a318477a5d66028796e607adb76e36d2676a3328353f95165450fc3163ce0c475a8ded9d0f87ed5224065eb519c94c515e6b307205e47b15111e29041e7b3888c89d32bdbc6f2d3a00cb1b11849b2cc65c59936608a8c8c3a2fa986707741963882a2e99ecabc341d65d232b450d49e053ee7734c8dbb70fcfb0775d2ef01fae84da2d31331972dc483c0ec0c55e05e1a69203a02388650322c04b7116d1b92dbad14ad59e329eef93195b2d558e5f682ea37ad2c67ad9a715f7
                else
                  0xaa1b66b92ad0d9ae77876d5858a1f3653c223e5dd10440cc8923275571ddf2670e2df1c47d69747f668ddc20354dcecdcf0050bcfecfd914fc1e574751e4a7b50898db4b597238b5761bfc11f4e7944c652e9d308c90f068ccf8c272df97656e469ea699da08126935ab5556506cdada61d948c67355aa4e47c3c332942aef63a775b173920887293735c24f22d36f0e216d9d5f67f42e3182636e728caa9412a1a6e6c1a4496838a8e69622a2664b811a28e178b43e76bcf5d8a1caae49ac1d5d1406a923523028b9d17f36ca5a4305ec005593c79257a7c554d0c545005093f285e28f77759b467c33a4696e79f0224c25824354265b9a8defc39e1ae712bee6ddc5a75048e33b1ab4a38a931568aeab2041e762c75b26651cc028765ba5529c237a8ac272380672bcc4fc96910390e4651af61e967649ec92c14ec9e4cb5dd4d77df8422
              else
                if c < 3 then
                  0xedb0276aeae0459d4a3f2cd71925806f934e9f5cab94072d8a63c68f26005b31f5019b205894e1e13e52241045502cb5b6d57237b95da01b3c0e847508e3337701f4c923ee4a405311e81abbc59b6f21606b640f187bb6734a4d94c9379b8c5698b613774a40be94eb5e1728aa5154e41c8a47250e7b193ba3b178e8c71e93a3cf02a2f54b7d8f23357a765e88d503f484a9465b9a8b01d0f2e494430d361b7df22c83bef21fbc5e206ce942e31079089006182f9ab2e6adac6e801e99e44181231a6f0d5562b470448a2e240089f30ddd5e2bc626b754918287cee0b83b1fcf340822fb7911d6242985b275f5b9a2b7f32a91404f115c4f27ea836dbc9b723dac53cc1d19a94a4d0702fa711190f2d6ed9258129f45a01843edbcbe10232dc4a2daf9008c98f22468824455f0a5e3583add4061e1651ae6bdb72f876c363b24e998b7e06cc
                else
                  if c < 4 then
                    0x5c9d5cd24a25ebb9c666b7cb20c887e2cf05719a98267a5e4273492a2c7334f389b197f13d13afedb766dad89d5f52998198ad546c5f6a93ed118b0cf03dc4cc00842d03c6ab9ea9c4fee1630cd6285bc83c1e4af2b1c4c605019c94bc5082ad3f29f01e16c33c4ebc8a6edbac40a76e54ba3e5dd7bc7520462dc35e7089609c95e1f136e97257f2b76198626782cbdd8c8a00665a0d779988412be4946806decee4e6fd9b790a59cdab0a337168687cd52183568e01c8db7b20c0a5c35b27716c69d16ba71abdb9b5d86aa2bce5242156351b7b974063ef893601e1441c53048fd3cc95da3791c04df2936e53b2eb863f7d87e7ca43ba6b44a7952d466ddf0e45a14b5303d74e7720b43c8e4ed0ab2cc53d87cbe0ead5ab84c23dd00c751c9a573ea8b9044636a46c0cca59ed03e10a07a1e17aab7356e652f385dfac78554975c25985eda
                  else
                    0x7c0e026ebebbdcaaf328640f594793512c4aa03829318cca63b5b10822862b10947614555893ef9ed821e0e0e21b73c74e99f6221734bc055178fa5556ca2352cb056f1916524e2375e46d969bc989cdb16886bc0367778d3d0702428f214e665e39afd5340c62ef34dc99cca6b1bcbd4054a57c1f8f218096d76f0e23aaa0c532574adaad9b3b177178918ceb01b0945b18a721d65747962f3edd81a274226b82322d9eb6c37b1305d491b22ea5822a2b5af482ee075bca168ddf6d44bd5633b694d8666d6e3120e41aa69724dd301c8650eceba6ebab565aa0caef091649103310f72e2010a9c9948b7dc43a5697efcda57c485067caed1bea0ac88702b081e7771929697d72f8d6b18c35688104e7462138868fb41ce1b42068d218338a42443ac1de728b05a14dd70f1d98d353a858afd886241936cd995249935d84c0e6e8c65ee38d6
            else
              if c < 2 then
                if c < 1 then
                  0x484271aaf88b790d68ecb0fa7e8b70ef7f0f7dfacdb080d3d30b3398565ba9bec5d92147c40aa3be6698c3a886e917e5aee05e14047819350032580e32b26f17adc81d1ad874957019f7a21813130530120e32d7bf6d2ee92b9fdb3c22014b881a2eb1227af9de7b21af10301a7382a843c295f55b1c1884de5e85bd77d95187b7d90e36d1f215732252c4c36b900cec814747ecdf29c57ce4afa77618e30cee8b32139883d20acf05ce8c948a9ef33ef291d5a605bafa92dad3086605013dd27a7033bb754abee737c650899b4513105ab63cbaa74144573f0c0719ac43bd922318b92ca68e62a88ed9a77e892ac89243518865c37bc39f1167a2f9bf9a606d0650b4d115783dc8496d006b5da214b78ead032096ec06041a93c8725e8491e23a26874b5075adabf3a4c4d54d76c0c15032b507875d4d035764975376d7ae2919f0890a754
                else
                  0x268e18b12e7446a66ed108862cdb430f38eae8b2caf06291089da8ac4aeac8c117ccb1ba9cb515a47795d28b6e8c385b39d54b0e8ca2c783d1c7be5f57789d8f3ca0a82e83e2200c22a573ccc936c95122656b89916e0cd72018a96dc9e7ba23042f3008c5df9d0b49ea6379912c05664bc2140c33373862a9489600d59531af263a2c550e6b88e90c25431251ea1e788462da14d6008e79393b1ca888f9e6a6eae06393da6e56340cdd0152ef39adf52890f01f95a7609894bc66e092cef8e538d6995a0b5656b8fa06e3073670fbbdb92a43545c529ea704d6c104469689210984288b85cac36a0ae9c57288ef2b1de999e5d1620b7e0ab5dc610ae882c4d0e4d85816536d53ad823dac549d4d7e52f3ae8bb8c6602aeb1a9b672db415c1322574d345b0f4e091b07a813673573ba17c256928f2af6611c93a099e0215d9eaa22e426b1c9
              else
                if c < 3 then
                  0x34540a295e2f8910520047643744409cdf208907154e4c13602d6ef374cf3f1eaf816dd5edd6d9563937d9758be6f63cdbc5eddf186e8725c5c8aae2c74a2420902c45ac221fc4a6583b797f64a01dba0adaaf04a5bd5ec45361e8c30a1a037b52d2299b879fb335ba57ba14b29311a8f07b7f5838bb4e8f714ec117c19b304c6dd83b59916c53e221606d2b1be640afb42196cdba84a0e75fa78562b2455ccd15de4b620370650b6656c19f8379c5d4522b9cdf9f732b185c2d987b0996641a953149de99837f909b5bae05d5a6eb1dc92275d33c0b4caf5956ca4307f21e3bce1f0e413134cbbafea41d40f052d4d32f71a026b9993107ba98b61404436bd76eee541a40e2a8305b04aa675ecf0678b7a54cd31352b226d2a8a5f30d0dd2fa688415b5e89bf29766cee7622c6b7797920ecac0cfc6e2b83f9222118cfc8dac0e983022a78
                else
                  0xc0fa6f8912d36c1713a38717adc56069a384807df0247e0206fc5fe969092f9a0e459e783d151bd655a54002745eb53b22e3a3883e68ac7e1386480e349833be67c1d213bc5ea72fc92ccc0e7eb7b8fd168a53b495a260f27a2e7114fcd69b45e55c4a04e199c207519ae123c76135ca539f25a296adadd6b7964955f586bed72f0738ea671e1835016df274fba3be0e996c6539f3f542d8dcde4aca8aa048c1541a21706b908a930da264200ccd755ccb0aa225c45534e49da638ca70b5ad272e47315d6d52c33e4b0a14e269aa1e9aa959bba18c9f0ec7c883da06518d981b1f6d16ee808d8cdb3ac2e3610d25651cec3881d0aeac7d1ba94579d14b2aaba06be597554ea34de9e6a35d8307ecd3b0262856e049a21b9f11f852393691d451352bda39a99fb36af79d4a543b6f150d418b948eeecc100335fcaca06d593e79aca449f8ed7
          else
            if b < 3 then
              if c < 1 then
                0x68cac33057a21a42179df47cb1d31fc1749e7e8b68e064a4b0a2cd8c76ef6ccc84b9debab3bc714e46c0d3811e6a14797196445b996e9182a05158a86bb7cfea8d337510e276431956e44387782b933c1d29724ad8b5ea5cb2d3c5c8999623b6af7966795d731b9d5e2f132008724b0496cdd69244c2b1980544222bb41a4076298d0596b9d951c48b9869260cebb8a536b59584ec3a7e88967d0f2058ea01b277d6d2dd26633f31503938bc26a83823cf4766c50162cebb50ad5f5b6e3273841f8738271e9391edb20e791f19cdb08128d3e3c99a1360f884d82eaf815bb951f246934fe599e1ceee41483159650e5324e7dc77c4de38918bb0b573b8837254c608650c0968eb3b46548950df1f02ccc52d1b62280c896d50db04931361f28767196891bab41f54e0bf17c24f02418705cebed1e10b4d78d056a5bd35daa21b70e398c2c2e
              else
                if c < 2 then
                  0xa256d8f0a12b8bb057ec4d34af3c080c718fe6c09285346e566ed5aac17acccb2d8190dc8d411472ec2229b4f89197986173c0d1cd2c90fc23b8cb6af03030c50d60562b911967273cc994b81b609f80eb2ddd9b88a91eb1d221a37a33b0d6ea680ed821bc568e17475de436e5ca3bcebeafb50b25b4ad22efa76eba4a8fe779e68c6439976de7d16e43ce25791f60515835d955c3d23925db47b451c860f2c49749059ed2a9862a3e354e5240a62f55f7e6ef3beb355b1eb56bc0647765008071ca0b29ea739663a9a554d22c05c2c89e8c8da8eaa475e71e5b966eb87661db18dad9aacee060584f37942c4d59699335b547e444edea98dadd51e9669e58449545cb5e36955ddbea54b1259449e9a5c8130e02b1a24b8dcf308c5e0bb13cd7ca3500bfb9d94a39b04cc40ec17bf61ba55fbf193349b3ba14c943559ab63df45427a752dc3
                else
                  0xa46e4759262dad80e92dcd69a494d7aa649e9e7bad2762064edd3648da42417ddb3b5d2622525802a0431f66c1c2a500d75262312bc5d51c9f21205aac383c0c1d73dea3e43606a7ed2d2a89ec813228e6085466d442d5eb0594c0d7dfc2a49f76e9839ea297653c6941e54e89bf156bb76a636cebb2c81aa8262fe2b20a66d411c42212b74b333027cec26424b6515e95cc45cc271d40412a5827c52203ebaba5762ea043ddf8a9d9c60b169a1845ec9bd67492e797159ad199d291eb3c01dfd7c8b6ed4de5ad253238172352b92798f7709128f2d047fb6fb1d93b9de64aa4e00cc23cef450c4925d5b2126e8454a0a42124b51b58f2c1ba04f8813976f64b6e7308b8a38f350ddeaa9738ed192f050541ad14a3c70c0781f3ecb521902af7a922e032d9a651163cc854c8db990b43408be6b11bebaeaa3c9d412dc28e895bf7114e023c5
            else
              if b < 4 then
                if c < 1 then
                  0x2b4df592b544b2e0437d499b0c094dc211f514030a1a89a33b473318842d6c75f8b0ba2b15098414cc876424cb77ac09c6298ed6d06366c9b1b4b0a72e4b0d18d19ef25b0b13baf70152c90994b0a4d4ef82acc3d1a35dd4b594a0a5c1ef45a188b39f480e44573b1d47bdeab23bd0d0d4627fb43b63638f6b20b86f63b492a09ab585b811b82e17388738fd25aa134335677b43b66d4f0940d2edfb718e263fcc41ac76536c9d99cf623c19a56eb23186c1e0b2d2ac5918292c188e2e41a59b4f085a20bdb332f4d6d0e329cf7229c660ed0240646a8d61c784cc4c3c5d07aea22bbb4f715ef0cdcc91b978c5f3ac8b19ae1c50c6eee0d85332c9c4e6e21a0aa1957528375cec49ef555a26c32f6948c2634c01644d0d0a61a4a57c901e8e61e24873a663ef665314d8625f4584de12ed7c3a79f2a839ecbc626b9f89873057a9ed0844d31
                else
                  0x22d5e89d2335a47b20f49fc7f6010b4509485781238ca16d40261d6200f4e5186ec3728165cc1e55dd30bb7ae5866fc032b9b1777463bbb5ee8746a750d72ccb061e8a58e95a0ade63d2b30b5b3855081e1b29ce80aafcd71bcdc8f37a2ee10907a3a9e0503b66ad14a3db31012ad01f7bc73405903355b75823ca8e4de6d299fad97ea6879de789a2c109874a8c2425ee9614abc1b5a62959843ada4d142387928a26a84bc89a1d94093b72a44dc3ec9bace625e04cb4d60e20c249661a52a80ec4a7bc06c053d6a1980801e6e8b4f23856d180617272832f75d8d4c1e0166b7cbb75be87465b482aea0a95bda939e9e46261f2f3169f30c25bf2ee689f164f1310b4cc00740c6e5c11e4fb35a3f3838663d28ae1dd5ba22e1267b69c123d70ae64088e51cd0d06169612a8f3016d781c5979b1142a6120fb46aab04542a35755867224c7
              else
                0x7cabd69108d691a36bd33877f0aaf9c144ba95674226cefab2b2a6eb0b28193413e63340125034137772872501c52c21d96ed1d00843790150166be1731ea5e73b214f76c3821c22c4c05c169f30bca2e2dfb8fad7a626549059c02693ac339ecae51d742ecd8212b79d660ad69421e32506cd8a6d303eed50caee48e766b7a25a0d07a7b357d9a4505454e715dae22e0481582ac1c0ce0c753a7e6eea812e37b2e3ce403a9620a6b67e820b7c5768153c5060a00f06d80328610274428814a48adbef1fae934d101c76fe62866263692a0ae02de5bb88a61aab14b42d1a5ed91f7908f27896177c90c684a7eb680f33b9b2e564dcaa6421944dcaa33ad12175968b1d50e9573d2ed6ce3a150589ee4287f2698500ac67e18ed655d88506343096a8f816202a6eb98a2d9bd52a177ae9c31fbf66e33958f368c702ad1ecda156ccc3c1a5c69
    else
      if a < 25 then
        if a < 24 then
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0xa08e56f35081a842b66dad22de8b70ec2eee2ae1a650b1d9aca5662a6ba605d25d6e24c94117bbdbbbfb82c5165048c2a1c4a0a595a2ec11b7614d8141e86cb9fe79353a7a5ab75b5907da5da62f9e89ad2e8cf56525b68076afc8c6245c0c0a4e58d6c90f0429c80c1fc21b6c8b6eb87ee43fcb3bdcba70d4c04b8a7c52a9a692280a2b98f587d670eda13848ce41a390fe58be560ce6380ff18e2e91652be27689de170dc4d34563a097e004d6a084986ad7f54a50778cb5f6e41aa3dcb726b5cb88054135216590a8b58550ea1d8b8b3bce217b28946c0dec847f5b76a8258f4c1ef761739796c308b18b4faf717c02b256cc724f1a95cd8fa9e2535156832e87c5c32243936854f87ceaf659641ac10333fc77beb27b8169026271c35c9469d4f64ebc1c82a62d8af5a521be832cc7d124683990bdc79e551d1e1c0198700d764215705
                else
                  0x1ec5287e682388ad75bb0701c528761f6932cac28d453c61217e27df9416b3baf9ec3509e69ecc48582ccf07042560277583eac949ace6069d255ec09cee97b98a900d552dd99a0360d4e21080c27b402ea2f1d636480f5da2ccd9bbf0f157f592c22d61c86de63387656653627ddbd0287b40f1093888c7e20750dd29578ae4aeaa13621078accb440e78552a6de5ed3b3e4fac70a62346f11ea64904e7e5851dbbba12977362ef5d37ccc95e63700529d004aae2583bae96b2381c786305ee80ac675fc5b8bf43d8739d5fe132b13378b3b2c78e6e67f5d5d4f1c38bd76eb1685c5e844a401fdaa0c8b3b3a7bb47519e33d4ca66ad7277de0f42d884c1925c88280d87eb64dc8de910c9ed94625a3548b244a92a01c71e1038660dba247bab4a9ba86394e515eaa2f24af06e214e485832c21e6ce187a6194b0f598e17d836d47423a3dd3
              else
                if c < 3 then
                  0xe9098adcfa16177c1a912cda3cb06bc229b6b9d79216aec563c8939ef9f76a10a3bdd4f36a17f7da481a1a49a6ad4c6e924dd5290dc40668644689c8703b4240263795edb69fbf1951a252c3935bd02e6499a82880a6c55b8ebca423baa215109e18cb0e0403949d898d380fa8696ccc51501646de01f3f1a2f3742ee65fb86454db18854163b25de8730b39b07f18dbcfcc08c73e37729882f316f556972e1280a80811da563849311c90e297c5536e752894b89510ab08631be042fb9ed78d690a1e06e2ead17a65823e44c5699a9ef64e6abbc234375fb443e9ee86b381bc6a1947d3335c0fe6e400cacceab21638e61e5466779ca39e0d76c956d364b24ee78b0184fadd1402ef158e544ea9139dd5c0990bcbc5e2533b5263c6768c02bc00324342a5dccc698203243350ab0c325a6d3bb0285725294117c81576d3aced4076924b9a4
                else
                  0x258806db794a84df054ed9e6c05a735e7ba0b7a1a0c161472178f27803a8a81a408ac5db6fbded8efc6984c117921f1dcbbd24dcab1ce471c1ab9aedd41733c1eede98d5aecd001082657c18049e2dec5d3e848143b90a2eb25345c6998fcbf0dbc2732132137d8cd72c7a52cf436c3cc9c9cb645b947286a735574106da52e039bd67505c258e10d3b892dc79bf06e43b9f321e842281d32cb82e0a88c59a29e32f672d457af9312b9d928563e044a3cd22b758618cdd9f6ef01c051d3477e3c888f93ab5b5e378f9cd169803ccd8b9f93a5ce0c178c7b1557791947d84eef0565d2ddf736503eb245147c727451876cad3484a0c78ca2ebadf276644401632d1cfdb8eea7a051daaf3afe280d9e70c767114c5140885954a6a3275ccb8c840150256728cb7f38501569044ba13c2d6043713c72442c1503d45293999639cc7f0762672d1d
            else
              if c < 1 then
                0xdd24b238059a0835f6a97544c8d3c2603dd416e6644074c00b1d389e0243f07720e5fe013f80960860765571dfee8b03a0fce304f6f55bc69eca7a3be85bf4c4a545bd6e753841811441b41c9002ba3e4a75cedc75606d8a7d5288d930800a59bafcca81030b43c74149e18a22d3d369cd8bb19377b84a079b301dafc0360f1c748dd9b34f25637bb2457c9258ceb6ed2d511f965d211dbe542754d34d1aefc8252412f2b78abb29e34cb8b7362a0cf3c5d0fc5418ce62478014891c94926518ee5e2a3cb0e55a4712d0c8ce7a8321ae6ae4812f2ab25e9f621bb48c513969a548ef284eeec2c62f5ac84bbc830b6f1f76872fe139de91a35ccd4bcf942d1d89c01ebcc3195a7c622c4133dfb54705640a3c804d12fa465c405fd560e2a1c408c5962a89f93189fbea90003c2440ac2c064b06af1b903bad8ddc11476e707302e8375d1c278
              else
                if c < 2 then
                  0x15fcc74a309e2d4453ad29320f490310899779f0c514517944a30ad5182221cace360e10dd3e74d15195a958d40804df5f6136267a70a0c85f96a1c1158a5f55eca454e3a85cdd0c0904fce1a8186f8e275ec8196a6412d4835d2e0c63deab11228371f2645fb0bd356a3864b0161f537ea4659ae8273293dcf95d356ddeef944d1b7aba12befa9f4e854414274e17e15155740285e6b22b5d0a4d2fcea431237c8550ae34eb62f08ea9a842d0e8dd640410ea4662d2e005e58609625ed22abc26cb50db5626d4e2c31851885529304e3dd25d205918bc88c3a934368501494ec8d803cb278644d5f2ab5f949b6e27e8db50184c159513bda4647e06e64b00b12eafd50ba998f60ce1fc20487cbb75528a004bb772f592ad0492d04889e6ba12b01ab90a3bd5f205c4bac8aee4c2ef60f5309456d39d0315ad0005bec83bd77a7682a28c58e
                else
                  0x9b24db061c2ea4618d67c7ab0ba3943d278a2c3e1189df196ddf0c1e21772d04524077810cec4fc5b2e64da2f07161aa5c0c93b63953e0d0c858fa269c72f707a30fc992e4e2c52b86cda89c08898687ee20530bd2b0bce8703b2a8483a51ac557ae6b089a825dba3b4fc1d01dfce07899b7c646d537aec93f01d441c3abcdb9fc30f732d53ced9b8959aafc18ab1941b86a9cda85542f2c789d0a2c954ec52dc816aab9a1229c30bd75c26ac172111049094a3578794f513e62d4468ce56105a11428aecdb13e813c4cfa0f54f89d0804f8e6923c61cad07883749716791a677a493884b555db9b785461cb1cb2ea9fa589cc730142ad62dde872db41f3a442ca6805c9e266b14beed156b2d05a9b1d05e2ce313d638a98810f2ede769aa0f5beb740456e78d576dcc439a6c017def31d0e38f5d54f2cc075a04543481e466b4e8615520c2
          else
            if b < 3 then
              if c < 1 then
                0x4bcafbc18842c9b0485688eb95062a273e2897b28d5c98569dc2291e0aa164d9a489c6f4132d1130ca51a684a15faf0007868d2087427b1bf48ac9f2f115eacf6a73d4155fd5f307dbbd18a0d912878754ccdce2bd53621a39c3859e6d6bb267b252d58dee406eb66800ec61adede12de268b03f308385245a30676ce5fb7312876ae14a3594cc44d3ae16c873a582950e3535d729ab26fcd7356c1ec6b1373028985c8877d504b935f2dd60f42ce7254d1369aea55a0c82f4d5befa26d7420b1e84e511e36f148c2cc373d69ab56a06fa35c9696d9edafbe4d5b5555b7c59b50ddde77647c0e4d4ce619949c9a5d2b529d10c4458e420604d0a42f3134b4d1467c50a3d61b045dc555b9e6957a1351d674094b45931ace83d431059357b15ac9e87fb978dee1085d11307bb4b068e16e6952505eff1173734bb6c7eb0d9b260ee6ec218319
              else
                0xd0648a40400151076ee7336ae935c29dd8b7c04408c44dce402f178232c81afbe90d380856c00db4d145e7b3e48854809821de89f942c18324b8394d594c628316e080862a3c34ba0ca35cc209c8340a2d4cb09c61618c5f87704a264c4f5860803782a1fbdba5fe533b19936147b422879e151c951ed4d0eafdcdf12814700517eb8129f36e80022c33a76a88a652748b2ceb928eda071972ac05cdd13f1fd70c22505a2a1cce460e17029914a2be441a46a02adc066a8b6b6ae1db69c8dd76b2ee10b4974dce219330a015bdd08eefc383466eabc111f4e88cb7790159dd9938b812dc7e9511284e1aaf0858ab91ec640c30340b4e31972dcd8bc566bb96f3acd74cf02e107bc3a4b79a2281948c1f0c8b00748c334a3eb0e8c8829aa081b78d0a4be2c68f8a71914b9232c8dcec94a0497983e23cc9f93c07a93717a44d6c46bbb27be6f
            else
              0x763a9e8ad8875b44fbc425aa593c7224c515ec2005863cc5d03b973b00e5f1029f53a05dce33888d370514775a598bdbd10ef48940eba27e6819802ea892a2562bcdc676a2aa92824133cc59fc219c1f3b567723795bc08f23a5727c4219b595ab3ec745276e5cd8f4adbe78a75538d566026b5aa8e3766b8b5d1c2277f730b5475ed1e2f0f4d26ef9d73f3e1d7c706a96cc4f9b1a226c25173c00831f4ee423067cf035147ba16f60f089d3a39649f233c9aa59a286693db18311f0b51796f656533984adf84976c949a9ee24453bdd714dd9ad259803cb16f814def249c6fb339c0581af524fdcd7d330b324050598e9fe4a49bb5295f35971b7743dfed011ae2de616120df493c9bc15c11ee4a2061735b5a64ee77c9d7c1009560c498382259e46a5a7889c7646cd07cb97036545e662a4cd5798eaf5da30109a7d4895bb53a495aa252
        else
          if b < 1 then
            if c < 1 then
              0x3aca76a003f86d65ecb75af6c192b9542c9f9c1b212106a3e418cb6ec9b93ed1108a1b40ca222bf002d9a440752311926d82b4e1adc24d50279dbd7cbf45c338e88247c6236245ab0538a4a1480f31ed9129a4ac119354b0652b03339151f69137bddc23156942d10a2c1f13739321d5c02012959cb8f097b89508273eedceb2551a6bd8ab796a762e22c860194af3368766042b98d3ef96026d5d4091b4b49c4a58d13ad57da5ec74f5d6749a0e8e90a2a40016bc7aa1aa575298adc98553d1a7ce6e401be6d02a0677254b032eef233a1aa394168d000a5401ec0ef8da6bc33c962bf3930ef5f1f3f403258f0a2c4cbaaec04114f61f7acee288d73b0a34502a8b331e816e601fb3c89288d46f92bba0d6abb48e4aa59218e89846d1d997f53e01dde941a315e0efb31ea9733e02f22a2547a755b661a8f372261cdcd13f64483dc48a124
            else
              if c < 2 then
                0x61a76e1e8f2f97a182c416b18c8d5288d61d2cce2e0b45d2c799e6a4747cea70fbea90c0cf3c8cd555375e38aae5dcbb043c6e7cb66dc2b8837288d016892d14278fec701284e0ee86a4e6ed26dac847634f12762e8354c984f60ac0ee3c9bb9d7590ff0b7567bcacb89208d01e5311867deb4119810b83681443b0827390a069fb2f11258a60e395a06e1f7cc7c2dc1df6da9cc7cd246754ae053f0c36021959a4d50fb555f82429aad74c1c29751c312d79cafaf08eabf9e816249cc02a2844cce9376e3bb98fbfbe567fcb857310ef1373aeb5ad4cb5dcf20d80d6e981019ba30b06736b9c2e2c12449314a364c493ec5d70c1ce1eac998b6a8cdf188a25247e0e3682244595baaee0e67560d8fc8675fbc61c4ec4f2adb28aa98f4ec5d9f1c57b822f70f349b9d69d6cb789c241c350d9af51d3cbc4e7d7a35242e558b8dfbca8cc9d8d
              else
                0xaa79669e5d87a41ed549a89946c2abf9208cafc87b5191acf09968708e695372092c3aab80efc6b3633ac1c60b413ca1c9ca24f606b75330d052269f2ae4f54266d19508e1598728ef32b0db87c6e7992776a9e0c358dd0deaf521184071025b4cc83e43162f380486541611c498fded2e530d81002b2fa4cd3636205a4a6c5d3ddabc8481a41c32e0056409181c1a3488a6acb040a0884595c0b7028f57ca30acb680486bc8c0891d6f3e60c6844109a4084a23f0a295b1982e8e5a81e62e0651173525d37396820cc27122c1398659e14211c9055fbf66ef9e35faa8224ab064a5c1518cdf07b17c90514c9524e21cf3e541f56ad907b87d670123677f87f9edba7adc7a3a44e09c90c3abe8ff150df94ba2cd99215df779a676de0122b781792e3790b173ca8e9db4e5e380c09191454b1ddca948caf2ac76e4c7896ec25f4b5678da08
          else
            if b < 2 then
              if c < 1 then
                0x8490cfda5410045765648b89207ad0c39da183b2d0234bef6a2ddb898324ca80ed8ddbc15ba9cc7c8869d955d84cd6c7c1b40663520a467d2ed401524460831a84c852c8e5734ceef197a31791778947b690a72038478ea976f0298828bb4910473ae056749be2b1e398a92e6b6a57b432775e2bada03c4f6125d225e714f013bb11154feb76710d6cae81c9cae9c64089c5355ab5959e9beb807682693aafb607790616965ce30ebc915f885305bef089eaca5351dcc84819ee09d3a5df72c38d3241744e741a819bc205acc63af6057cc3575c59632d257e97a02a3572264c0545f110f31deb456e3a14462f3a57dd3aace8da19f87b6dfa876235be7e76aae2f55e855561f9289c0c803a6c51b23cb8069a227410d58213e7587a9939058bca5894c73202059a860183373952a4defe4618c884a7b44054b52f3cd5fada03f72684d9b93
              else
                0x39e13b38735e59dc245345f7a67c2ecf706feb98eb500c1d7d8358413beeba2284e269633f6b2d622de6d374f6b38288b8c4f9a36bce79a4686f2b15f16784dc7d36e5cbcb2723f62150b3c9d9b0c2d10a548e51c7c147d340b85133b0d86209385705eaa363300483445e74dc93284f2b58c874f761e8cf32ce3064a47872159e4d49e876770728c8215dd05b583b809cb9b2cb85c9535cb6b2e182cdb57ae8452235fdf1b6c6359d3cecd332b26c5b05156c627cb2d0926871254cb77b7db9a5d1c17224fa692eaae864a239585c4fc8f150ae75a07489de9964dc15995cf908425ca32ca2736a760f1128adb7a181b77bf1b1591e57b0c4c1160b04a921afb1f355f7da5b23537553b61e7ea4230ac70ccc87c9653b626766b79955c487cba5e3a746824d3ad16042ae223ee9496f954f14bc20b2f601f3375b74b0c18591e49ec67774c
            else
              0x75fd6207accb3f8382a56b91ade7f9eebd7796f18fbd8d35e0fe10d7534d48af15629e711cb08f6124d641494ad57852edbe914e812718d40d897f084ce308239bd98334b9ea8302d9b4ee96e6c25ccc93766e5fdb6a0785cad2634d400b55ad3dd80ba0687a19729d37ce0f87bdfb645237bcde32ef204edec5870dbba0cf3a5558a6227a94942f5557df015804f4f15e1cf6855e66c11c1d272bd7bb602a803cb91811f7ef79b59e0995e786502de7bc2cfa68674b93b11d4ef005d7acd15020642ed815fc75cc34aaf8eecf16a01645e58ac4e98a8317e0292e8aab98575a44b8fc7845dc4cc7a848014f25e5c9774af535de89e7a8578e58790ae61f160d8353395590087e15ea1bac1596594cb04c2e64a6d0c4b6aaccec8d5493424e150b61ba2764539e465ae202a14752ec3f4cc4697ea7660bf5b8b6591c7094e9d444e1313bba7
      else
        if a < 26 then
          if b < 1 then
            if c < 1 then
              0x5950a328984512f9a385caba656d8d9ae2bcd331509288c47d75d35a1b4a5c37224e5b5b0bbc672d849642f8ecb7c2605a2a1c399ea72fa3c46a83610aea3559488f1c640ddada934b8d9d0e3638654e05befe203336ae1584f675dcaf5c6ca7b1e17686f04297349f44e08740ce169dcac4b1dd7728a3cc8c2c2b58f8169772df62837a29c9bc170892d0aac1c76a8d51e1cc701e4dba46c2501988bbae3b1f79cd560edc737db1380047e6257b748ebad1ed570ae7e9aa8ade6c6cb7013764627e2a0cd0d516ae08508a608c8937aee4806adb6216085330e2b16007e369381439b31ccdd8ad4427d7ee5859b8eb87ddba8143bf277394ebf057d6034ae8bcd72dacf0ebc22c249ab8a03a7c801357686352086a65028f751a73319b593746568483431764998222e25c2c5dbb541b568b0d78773d81aa6477409335196de58808742a5a5
            else
              0x9f50ede180172db8ab28f6e77278078c523ad5582054bd8dcca2a1a9bbb25c8caf3101481c1966d04a991c8e73eb95a208fa30d725f95af73246c30d30b68b6dbaa56b3d619bb66c59db247b1cf7a52e039573ab990bb03711837a3c86d8b9485247d4e667df62521b497329bd02ae969ccc6e02d0c7356d0a9ecc2081cd41571bef42f1dadef50201081463b3372f38a95055dd205e01de050cfe8934a6b2c96b1d6db638c7c3f1e24ac115a71051b823c44956d346a059f753afba22f00a16d394dccede1d8e9514de8635196ece50c43c07ba7724b9c774303c8e686674a55d9ccb8b1da6639391cfd2ae62dd66a505c230ade184879c9f8b08d170da9b0cb165b0580c5005a411921e08731d50c6f43bc5e4bc22242cb2b4b95be1427b4c0a609b40650b9c5982211bf794d7696071c511b7e048d54b2622d7cf9d5d26c3d18974f4350
          else
            0xc3891530c076c03968365c45e44b83d8e6db9b86a2c98c5df474d72aef5022ac153cd6c9c2023bd78571a8192b1adfcb22ed435ad0eb15b5e112f0bb59a600e355771ae4c6704442afb052b76131992d642020c34126bea8359452855edc9a30b7771c22d7c790b47eaa56883192d241e9b53b68f8ca0db0197efa8012770a19e248a5b1bcbcb60863c3b61068e069a0fb2632e038db8bcbcaf69027e89d4375992e78ec59e6b221a4059d12d9ab4055a85b1305a95bc12da151c7dd9384e3679179044c27c18e6092c9e47ae9b293f983ceb6063408154e7cb50d747f7bc361116cebaa1df275130e4412c9fd16dc47074ac728bafc6620a975d98bcbd1ade092065ac5dea389c5f1aeae0325ce9bed058b1855a5b80dba3d95e0770e42ef0ad25b6f3a66fc9905880ae888674a758cb131c8137e35ace3d8441616bcd34cc570160d33b3
        else
          0x18f16a2950e838f3688f10d0ee2753819201d8fdc77fa3738c5e6e7074723e6c11a19561c3ba66c3cca1ae40ccd259a9dafe618647a9c016ab9d2c9ae55cba683b93386c2526c1408c341d3ddd5c6684412e4179028d118440aad134d07a0e87ae5a703887493573a67617172f1384d5765bb970c9cbc22cf1bab3b18ebc0f1dc1679332cd63b5137e90b1c7320ed045bd57b3e0b6aef363d52aaa067f6a84535a905086e1a71808dea55c723c86a91630548cd72f042ed0f07c6001826cda585ecc2a9cd47699e61cc9651a957e6faf5182ca22aa923bfac7cecb4353d36e6b49cf80e8b46652d379fca02a3a60f5249cc073c757362cc4239d808145111b607b1d78b0600ad7cab33487e306a46f05eec94cbbb58f20c03c446e0e72c220d87583e61225564e2af2b1b9c780bd90987e8ae86e449f7da87e569ca4e8063c036120dc2a4d7

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 11008)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 5504)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2752)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1376)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 688)) &&& 0xffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff
  let x := (x ||| (x <<< 344)) &&& 0xffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff
  let x := (x ||| (x <<< 172)) &&& 0xffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff
  let x := (x ||| (x <<< 86)) &&& 0xfff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff
  let x := (x ||| (x <<< 43)) &&& 0x7e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 61 49 63 8796093022207 434 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 64 :=
  certifiedLie 61 49 63 8796093022207 434 pick data valid

#print axioms TasakaFour.Packed.N064.iso
end TasakaFour.Packed.N064
