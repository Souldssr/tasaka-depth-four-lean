import FourLieCertificate

/-! Kernel-checked witness for weight 62. -/
namespace TasakaFour.Packed.N062
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 25 :=
  if i < 195 then
    if i < 97 then
      if i < 48 then
        if i < 24 then
          if i < 12 then
            if i < 6 then
              if i < 3 then
                if i < 1 then
                  ⟨0,1,0,24,rfl⟩
                else
                  if i < 2 then
                    ⟨0,1,1,23,rfl⟩
                  else
                    ⟨0,1,2,22,rfl⟩
              else
                if i < 4 then
                  ⟨0,1,3,21,rfl⟩
                else
                  if i < 5 then
                    ⟨0,1,4,20,rfl⟩
                  else
                    ⟨0,1,5,19,rfl⟩
            else
              if i < 9 then
                if i < 7 then
                  ⟨0,1,6,18,rfl⟩
                else
                  if i < 8 then
                    ⟨0,1,7,17,rfl⟩
                  else
                    ⟨0,1,8,16,rfl⟩
              else
                if i < 10 then
                  ⟨0,1,9,15,rfl⟩
                else
                  if i < 11 then
                    ⟨0,1,10,14,rfl⟩
                  else
                    ⟨0,1,11,13,rfl⟩
          else
            if i < 18 then
              if i < 15 then
                if i < 13 then
                  ⟨0,1,12,12,rfl⟩
                else
                  if i < 14 then
                    ⟨0,1,13,11,rfl⟩
                  else
                    ⟨0,1,14,10,rfl⟩
              else
                if i < 16 then
                  ⟨0,1,15,9,rfl⟩
                else
                  if i < 17 then
                    ⟨0,1,16,8,rfl⟩
                  else
                    ⟨0,1,17,7,rfl⟩
            else
              if i < 21 then
                if i < 19 then
                  ⟨0,1,18,6,rfl⟩
                else
                  if i < 20 then
                    ⟨0,1,19,5,rfl⟩
                  else
                    ⟨0,1,20,4,rfl⟩
              else
                if i < 22 then
                  ⟨0,2,0,23,rfl⟩
                else
                  if i < 23 then
                    ⟨0,2,1,22,rfl⟩
                  else
                    ⟨0,2,2,21,rfl⟩
        else
          if i < 36 then
            if i < 30 then
              if i < 27 then
                if i < 25 then
                  ⟨0,2,3,20,rfl⟩
                else
                  if i < 26 then
                    ⟨0,2,4,19,rfl⟩
                  else
                    ⟨0,2,5,18,rfl⟩
              else
                if i < 28 then
                  ⟨0,2,6,17,rfl⟩
                else
                  if i < 29 then
                    ⟨0,2,7,16,rfl⟩
                  else
                    ⟨0,2,8,15,rfl⟩
            else
              if i < 33 then
                if i < 31 then
                  ⟨0,2,9,14,rfl⟩
                else
                  if i < 32 then
                    ⟨0,2,10,13,rfl⟩
                  else
                    ⟨0,2,11,12,rfl⟩
              else
                if i < 34 then
                  ⟨0,2,12,11,rfl⟩
                else
                  if i < 35 then
                    ⟨0,2,13,10,rfl⟩
                  else
                    ⟨0,2,14,9,rfl⟩
          else
            if i < 42 then
              if i < 39 then
                if i < 37 then
                  ⟨0,2,15,8,rfl⟩
                else
                  if i < 38 then
                    ⟨0,2,16,7,rfl⟩
                  else
                    ⟨0,2,17,6,rfl⟩
              else
                if i < 40 then
                  ⟨0,2,18,5,rfl⟩
                else
                  if i < 41 then
                    ⟨0,2,19,4,rfl⟩
                  else
                    ⟨0,3,1,21,rfl⟩
            else
              if i < 45 then
                if i < 43 then
                  ⟨0,3,2,20,rfl⟩
                else
                  if i < 44 then
                    ⟨0,3,3,19,rfl⟩
                  else
                    ⟨0,3,4,18,rfl⟩
              else
                if i < 46 then
                  ⟨0,3,5,17,rfl⟩
                else
                  if i < 47 then
                    ⟨0,3,6,16,rfl⟩
                  else
                    ⟨0,3,7,15,rfl⟩
      else
        if i < 72 then
          if i < 60 then
            if i < 54 then
              if i < 51 then
                if i < 49 then
                  ⟨0,3,8,14,rfl⟩
                else
                  if i < 50 then
                    ⟨0,3,9,13,rfl⟩
                  else
                    ⟨0,3,10,12,rfl⟩
              else
                if i < 52 then
                  ⟨0,3,11,11,rfl⟩
                else
                  if i < 53 then
                    ⟨0,3,12,10,rfl⟩
                  else
                    ⟨0,3,13,9,rfl⟩
            else
              if i < 57 then
                if i < 55 then
                  ⟨0,3,14,8,rfl⟩
                else
                  if i < 56 then
                    ⟨0,3,15,7,rfl⟩
                  else
                    ⟨0,3,16,6,rfl⟩
              else
                if i < 58 then
                  ⟨0,3,17,5,rfl⟩
                else
                  if i < 59 then
                    ⟨0,3,18,4,rfl⟩
                  else
                    ⟨0,3,19,3,rfl⟩
          else
            if i < 66 then
              if i < 63 then
                if i < 61 then
                  ⟨0,4,0,21,rfl⟩
                else
                  if i < 62 then
                    ⟨0,4,1,20,rfl⟩
                  else
                    ⟨0,4,2,19,rfl⟩
              else
                if i < 64 then
                  ⟨0,4,3,18,rfl⟩
                else
                  if i < 65 then
                    ⟨0,4,4,17,rfl⟩
                  else
                    ⟨0,4,5,16,rfl⟩
            else
              if i < 69 then
                if i < 67 then
                  ⟨0,4,6,15,rfl⟩
                else
                  if i < 68 then
                    ⟨0,4,7,14,rfl⟩
                  else
                    ⟨0,4,8,13,rfl⟩
              else
                if i < 70 then
                  ⟨0,4,9,12,rfl⟩
                else
                  if i < 71 then
                    ⟨0,4,10,11,rfl⟩
                  else
                    ⟨0,4,11,10,rfl⟩
        else
          if i < 84 then
            if i < 78 then
              if i < 75 then
                if i < 73 then
                  ⟨0,4,12,9,rfl⟩
                else
                  if i < 74 then
                    ⟨0,4,13,8,rfl⟩
                  else
                    ⟨0,4,14,7,rfl⟩
              else
                if i < 76 then
                  ⟨0,4,15,6,rfl⟩
                else
                  if i < 77 then
                    ⟨0,4,16,5,rfl⟩
                  else
                    ⟨0,4,17,4,rfl⟩
            else
              if i < 81 then
                if i < 79 then
                  ⟨0,5,1,19,rfl⟩
                else
                  if i < 80 then
                    ⟨0,5,2,18,rfl⟩
                  else
                    ⟨0,5,3,17,rfl⟩
              else
                if i < 82 then
                  ⟨0,5,4,16,rfl⟩
                else
                  if i < 83 then
                    ⟨0,5,5,15,rfl⟩
                  else
                    ⟨0,5,6,14,rfl⟩
          else
            if i < 90 then
              if i < 87 then
                if i < 85 then
                  ⟨0,5,7,13,rfl⟩
                else
                  if i < 86 then
                    ⟨0,5,8,12,rfl⟩
                  else
                    ⟨0,5,9,11,rfl⟩
              else
                if i < 88 then
                  ⟨0,5,10,10,rfl⟩
                else
                  if i < 89 then
                    ⟨0,5,11,9,rfl⟩
                  else
                    ⟨0,5,12,8,rfl⟩
            else
              if i < 93 then
                if i < 91 then
                  ⟨0,5,13,7,rfl⟩
                else
                  if i < 92 then
                    ⟨0,5,14,6,rfl⟩
                  else
                    ⟨0,5,15,5,rfl⟩
              else
                if i < 95 then
                  if i < 94 then
                    ⟨0,5,16,4,rfl⟩
                  else
                    ⟨0,5,17,3,rfl⟩
                else
                  if i < 96 then
                    ⟨0,6,1,18,rfl⟩
                  else
                    ⟨0,6,2,17,rfl⟩
    else
      if i < 146 then
        if i < 121 then
          if i < 109 then
            if i < 103 then
              if i < 100 then
                if i < 98 then
                  ⟨0,6,3,16,rfl⟩
                else
                  if i < 99 then
                    ⟨0,6,4,15,rfl⟩
                  else
                    ⟨0,6,5,14,rfl⟩
              else
                if i < 101 then
                  ⟨0,6,6,13,rfl⟩
                else
                  if i < 102 then
                    ⟨0,6,7,12,rfl⟩
                  else
                    ⟨0,6,8,11,rfl⟩
            else
              if i < 106 then
                if i < 104 then
                  ⟨0,6,9,10,rfl⟩
                else
                  if i < 105 then
                    ⟨0,6,10,9,rfl⟩
                  else
                    ⟨0,6,11,8,rfl⟩
              else
                if i < 107 then
                  ⟨0,6,12,7,rfl⟩
                else
                  if i < 108 then
                    ⟨0,6,13,6,rfl⟩
                  else
                    ⟨0,6,14,5,rfl⟩
          else
            if i < 115 then
              if i < 112 then
                if i < 110 then
                  ⟨0,6,15,4,rfl⟩
                else
                  if i < 111 then
                    ⟨0,6,17,2,rfl⟩
                  else
                    ⟨0,7,1,17,rfl⟩
              else
                if i < 113 then
                  ⟨0,7,2,16,rfl⟩
                else
                  if i < 114 then
                    ⟨0,7,3,15,rfl⟩
                  else
                    ⟨0,7,4,14,rfl⟩
            else
              if i < 118 then
                if i < 116 then
                  ⟨0,7,5,13,rfl⟩
                else
                  if i < 117 then
                    ⟨0,7,6,12,rfl⟩
                  else
                    ⟨0,7,7,11,rfl⟩
              else
                if i < 119 then
                  ⟨0,7,8,10,rfl⟩
                else
                  if i < 120 then
                    ⟨0,7,9,9,rfl⟩
                  else
                    ⟨0,7,10,8,rfl⟩
        else
          if i < 133 then
            if i < 127 then
              if i < 124 then
                if i < 122 then
                  ⟨0,7,11,7,rfl⟩
                else
                  if i < 123 then
                    ⟨0,7,12,6,rfl⟩
                  else
                    ⟨0,7,13,5,rfl⟩
              else
                if i < 125 then
                  ⟨0,7,14,4,rfl⟩
                else
                  if i < 126 then
                    ⟨0,7,15,3,rfl⟩
                  else
                    ⟨0,8,2,15,rfl⟩
            else
              if i < 130 then
                if i < 128 then
                  ⟨0,8,3,14,rfl⟩
                else
                  if i < 129 then
                    ⟨0,8,4,13,rfl⟩
                  else
                    ⟨0,8,5,12,rfl⟩
              else
                if i < 131 then
                  ⟨0,8,6,11,rfl⟩
                else
                  if i < 132 then
                    ⟨0,8,7,10,rfl⟩
                  else
                    ⟨0,8,8,9,rfl⟩
          else
            if i < 139 then
              if i < 136 then
                if i < 134 then
                  ⟨0,8,9,8,rfl⟩
                else
                  if i < 135 then
                    ⟨0,8,10,7,rfl⟩
                  else
                    ⟨0,8,11,6,rfl⟩
              else
                if i < 137 then
                  ⟨0,8,12,5,rfl⟩
                else
                  if i < 138 then
                    ⟨0,8,13,4,rfl⟩
                  else
                    ⟨0,8,14,3,rfl⟩
            else
              if i < 142 then
                if i < 140 then
                  ⟨0,9,1,15,rfl⟩
                else
                  if i < 141 then
                    ⟨0,9,2,14,rfl⟩
                  else
                    ⟨0,9,3,13,rfl⟩
              else
                if i < 144 then
                  if i < 143 then
                    ⟨0,9,4,12,rfl⟩
                  else
                    ⟨0,9,5,11,rfl⟩
                else
                  if i < 145 then
                    ⟨0,9,6,10,rfl⟩
                  else
                    ⟨0,9,7,9,rfl⟩
      else
        if i < 170 then
          if i < 158 then
            if i < 152 then
              if i < 149 then
                if i < 147 then
                  ⟨0,9,8,8,rfl⟩
                else
                  if i < 148 then
                    ⟨0,9,9,7,rfl⟩
                  else
                    ⟨0,9,10,6,rfl⟩
              else
                if i < 150 then
                  ⟨0,9,11,5,rfl⟩
                else
                  if i < 151 then
                    ⟨0,9,12,4,rfl⟩
                  else
                    ⟨0,9,13,3,rfl⟩
            else
              if i < 155 then
                if i < 153 then
                  ⟨0,9,14,2,rfl⟩
                else
                  if i < 154 then
                    ⟨0,10,2,13,rfl⟩
                  else
                    ⟨0,10,3,12,rfl⟩
              else
                if i < 156 then
                  ⟨0,10,4,11,rfl⟩
                else
                  if i < 157 then
                    ⟨0,10,5,10,rfl⟩
                  else
                    ⟨0,10,6,9,rfl⟩
          else
            if i < 164 then
              if i < 161 then
                if i < 159 then
                  ⟨0,10,7,8,rfl⟩
                else
                  if i < 160 then
                    ⟨0,10,8,7,rfl⟩
                  else
                    ⟨0,10,9,6,rfl⟩
              else
                if i < 162 then
                  ⟨0,10,10,5,rfl⟩
                else
                  if i < 163 then
                    ⟨0,10,11,4,rfl⟩
                  else
                    ⟨0,10,12,3,rfl⟩
            else
              if i < 167 then
                if i < 165 then
                  ⟨0,11,2,12,rfl⟩
                else
                  if i < 166 then
                    ⟨0,11,3,11,rfl⟩
                  else
                    ⟨0,11,4,10,rfl⟩
              else
                if i < 168 then
                  ⟨0,11,5,9,rfl⟩
                else
                  if i < 169 then
                    ⟨0,11,6,8,rfl⟩
                  else
                    ⟨0,11,7,7,rfl⟩
        else
          if i < 182 then
            if i < 176 then
              if i < 173 then
                if i < 171 then
                  ⟨0,11,8,6,rfl⟩
                else
                  if i < 172 then
                    ⟨0,11,9,5,rfl⟩
                  else
                    ⟨0,11,10,4,rfl⟩
              else
                if i < 174 then
                  ⟨0,11,11,3,rfl⟩
                else
                  if i < 175 then
                    ⟨0,11,12,2,rfl⟩
                  else
                    ⟨0,12,2,11,rfl⟩
            else
              if i < 179 then
                if i < 177 then
                  ⟨0,12,3,10,rfl⟩
                else
                  if i < 178 then
                    ⟨0,12,4,9,rfl⟩
                  else
                    ⟨0,12,5,8,rfl⟩
              else
                if i < 180 then
                  ⟨0,12,6,7,rfl⟩
                else
                  if i < 181 then
                    ⟨0,12,7,6,rfl⟩
                  else
                    ⟨0,12,8,5,rfl⟩
          else
            if i < 188 then
              if i < 185 then
                if i < 183 then
                  ⟨0,12,9,4,rfl⟩
                else
                  if i < 184 then
                    ⟨0,12,10,3,rfl⟩
                  else
                    ⟨0,12,11,2,rfl⟩
              else
                if i < 186 then
                  ⟨0,13,3,9,rfl⟩
                else
                  if i < 187 then
                    ⟨0,13,4,8,rfl⟩
                  else
                    ⟨0,13,5,7,rfl⟩
            else
              if i < 191 then
                if i < 189 then
                  ⟨0,13,6,6,rfl⟩
                else
                  if i < 190 then
                    ⟨0,13,7,5,rfl⟩
                  else
                    ⟨0,13,8,4,rfl⟩
              else
                if i < 193 then
                  if i < 192 then
                    ⟨0,13,9,3,rfl⟩
                  else
                    ⟨0,14,2,9,rfl⟩
                else
                  if i < 194 then
                    ⟨0,14,3,8,rfl⟩
                  else
                    ⟨0,14,4,7,rfl⟩
  else
    if i < 293 then
      if i < 244 then
        if i < 219 then
          if i < 207 then
            if i < 201 then
              if i < 198 then
                if i < 196 then
                  ⟨0,14,5,6,rfl⟩
                else
                  if i < 197 then
                    ⟨0,14,6,5,rfl⟩
                  else
                    ⟨0,14,7,4,rfl⟩
              else
                if i < 199 then
                  ⟨0,14,8,3,rfl⟩
                else
                  if i < 200 then
                    ⟨0,15,3,7,rfl⟩
                  else
                    ⟨0,15,4,6,rfl⟩
            else
              if i < 204 then
                if i < 202 then
                  ⟨0,15,5,5,rfl⟩
                else
                  if i < 203 then
                    ⟨0,15,6,4,rfl⟩
                  else
                    ⟨0,15,7,3,rfl⟩
              else
                if i < 205 then
                  ⟨0,15,9,1,rfl⟩
                else
                  if i < 206 then
                    ⟨0,16,4,5,rfl⟩
                  else
                    ⟨0,16,5,4,rfl⟩
          else
            if i < 213 then
              if i < 210 then
                if i < 208 then
                  ⟨0,16,6,3,rfl⟩
                else
                  if i < 209 then
                    ⟨0,17,2,6,rfl⟩
                  else
                    ⟨0,17,3,5,rfl⟩
              else
                if i < 211 then
                  ⟨0,17,4,4,rfl⟩
                else
                  if i < 212 then
                    ⟨0,17,5,3,rfl⟩
                  else
                    ⟨0,17,6,2,rfl⟩
            else
              if i < 216 then
                if i < 214 then
                  ⟨1,3,1,20,rfl⟩
                else
                  if i < 215 then
                    ⟨1,3,2,19,rfl⟩
                  else
                    ⟨1,3,3,18,rfl⟩
              else
                if i < 217 then
                  ⟨1,3,4,17,rfl⟩
                else
                  if i < 218 then
                    ⟨1,3,5,16,rfl⟩
                  else
                    ⟨1,3,6,15,rfl⟩
        else
          if i < 231 then
            if i < 225 then
              if i < 222 then
                if i < 220 then
                  ⟨1,3,7,14,rfl⟩
                else
                  if i < 221 then
                    ⟨1,3,8,13,rfl⟩
                  else
                    ⟨1,3,9,12,rfl⟩
              else
                if i < 223 then
                  ⟨1,3,10,11,rfl⟩
                else
                  if i < 224 then
                    ⟨1,3,11,10,rfl⟩
                  else
                    ⟨1,3,12,9,rfl⟩
            else
              if i < 228 then
                if i < 226 then
                  ⟨1,3,13,8,rfl⟩
                else
                  if i < 227 then
                    ⟨1,3,14,7,rfl⟩
                  else
                    ⟨1,3,15,6,rfl⟩
              else
                if i < 229 then
                  ⟨1,3,16,5,rfl⟩
                else
                  if i < 230 then
                    ⟨1,4,2,18,rfl⟩
                  else
                    ⟨1,4,3,17,rfl⟩
          else
            if i < 237 then
              if i < 234 then
                if i < 232 then
                  ⟨1,4,4,16,rfl⟩
                else
                  if i < 233 then
                    ⟨1,4,5,15,rfl⟩
                  else
                    ⟨1,4,6,14,rfl⟩
              else
                if i < 235 then
                  ⟨1,4,7,13,rfl⟩
                else
                  if i < 236 then
                    ⟨1,4,8,12,rfl⟩
                  else
                    ⟨1,4,9,11,rfl⟩
            else
              if i < 240 then
                if i < 238 then
                  ⟨1,4,10,10,rfl⟩
                else
                  if i < 239 then
                    ⟨1,4,11,9,rfl⟩
                  else
                    ⟨1,4,12,8,rfl⟩
              else
                if i < 242 then
                  if i < 241 then
                    ⟨1,4,13,7,rfl⟩
                  else
                    ⟨1,4,14,6,rfl⟩
                else
                  if i < 243 then
                    ⟨1,4,15,5,rfl⟩
                  else
                    ⟨1,4,16,4,rfl⟩
      else
        if i < 268 then
          if i < 256 then
            if i < 250 then
              if i < 247 then
                if i < 245 then
                  ⟨1,5,2,17,rfl⟩
                else
                  if i < 246 then
                    ⟨1,5,3,16,rfl⟩
                  else
                    ⟨1,5,4,15,rfl⟩
              else
                if i < 248 then
                  ⟨1,5,5,14,rfl⟩
                else
                  if i < 249 then
                    ⟨1,5,6,13,rfl⟩
                  else
                    ⟨1,5,7,12,rfl⟩
            else
              if i < 253 then
                if i < 251 then
                  ⟨1,5,8,11,rfl⟩
                else
                  if i < 252 then
                    ⟨1,5,9,10,rfl⟩
                  else
                    ⟨1,5,10,9,rfl⟩
              else
                if i < 254 then
                  ⟨1,5,11,8,rfl⟩
                else
                  if i < 255 then
                    ⟨1,5,12,7,rfl⟩
                  else
                    ⟨1,5,13,6,rfl⟩
          else
            if i < 262 then
              if i < 259 then
                if i < 257 then
                  ⟨1,5,14,5,rfl⟩
                else
                  if i < 258 then
                    ⟨1,5,15,4,rfl⟩
                  else
                    ⟨1,6,2,16,rfl⟩
              else
                if i < 260 then
                  ⟨1,6,3,15,rfl⟩
                else
                  if i < 261 then
                    ⟨1,6,4,14,rfl⟩
                  else
                    ⟨1,6,5,13,rfl⟩
            else
              if i < 265 then
                if i < 263 then
                  ⟨1,6,6,12,rfl⟩
                else
                  if i < 264 then
                    ⟨1,6,7,11,rfl⟩
                  else
                    ⟨1,6,8,10,rfl⟩
              else
                if i < 266 then
                  ⟨1,6,9,9,rfl⟩
                else
                  if i < 267 then
                    ⟨1,6,10,8,rfl⟩
                  else
                    ⟨1,6,11,7,rfl⟩
        else
          if i < 280 then
            if i < 274 then
              if i < 271 then
                if i < 269 then
                  ⟨1,6,12,6,rfl⟩
                else
                  if i < 270 then
                    ⟨1,6,13,5,rfl⟩
                  else
                    ⟨1,6,14,4,rfl⟩
              else
                if i < 272 then
                  ⟨1,7,3,14,rfl⟩
                else
                  if i < 273 then
                    ⟨1,7,4,13,rfl⟩
                  else
                    ⟨1,7,5,12,rfl⟩
            else
              if i < 277 then
                if i < 275 then
                  ⟨1,7,6,11,rfl⟩
                else
                  if i < 276 then
                    ⟨1,7,7,10,rfl⟩
                  else
                    ⟨1,7,8,9,rfl⟩
              else
                if i < 278 then
                  ⟨1,7,9,8,rfl⟩
                else
                  if i < 279 then
                    ⟨1,7,10,7,rfl⟩
                  else
                    ⟨1,7,11,6,rfl⟩
          else
            if i < 286 then
              if i < 283 then
                if i < 281 then
                  ⟨1,7,12,5,rfl⟩
                else
                  if i < 282 then
                    ⟨1,7,13,4,rfl⟩
                  else
                    ⟨1,8,3,13,rfl⟩
              else
                if i < 284 then
                  ⟨1,8,4,12,rfl⟩
                else
                  if i < 285 then
                    ⟨1,8,5,11,rfl⟩
                  else
                    ⟨1,8,6,10,rfl⟩
            else
              if i < 289 then
                if i < 287 then
                  ⟨1,8,7,9,rfl⟩
                else
                  if i < 288 then
                    ⟨1,8,8,8,rfl⟩
                  else
                    ⟨1,8,9,7,rfl⟩
              else
                if i < 291 then
                  if i < 290 then
                    ⟨1,8,10,6,rfl⟩
                  else
                    ⟨1,8,11,5,rfl⟩
                else
                  if i < 292 then
                    ⟨1,8,12,4,rfl⟩
                  else
                    ⟨1,8,13,3,rfl⟩
    else
      if i < 342 then
        if i < 317 then
          if i < 305 then
            if i < 299 then
              if i < 296 then
                if i < 294 then
                  ⟨1,9,1,14,rfl⟩
                else
                  if i < 295 then
                    ⟨1,9,3,12,rfl⟩
                  else
                    ⟨1,9,4,11,rfl⟩
              else
                if i < 297 then
                  ⟨1,9,5,10,rfl⟩
                else
                  if i < 298 then
                    ⟨1,9,6,9,rfl⟩
                  else
                    ⟨1,9,7,8,rfl⟩
            else
              if i < 302 then
                if i < 300 then
                  ⟨1,9,8,7,rfl⟩
                else
                  if i < 301 then
                    ⟨1,9,9,6,rfl⟩
                  else
                    ⟨1,9,10,5,rfl⟩
              else
                if i < 303 then
                  ⟨1,9,11,4,rfl⟩
                else
                  if i < 304 then
                    ⟨1,10,3,11,rfl⟩
                  else
                    ⟨1,10,4,10,rfl⟩
          else
            if i < 311 then
              if i < 308 then
                if i < 306 then
                  ⟨1,10,5,9,rfl⟩
                else
                  if i < 307 then
                    ⟨1,10,6,8,rfl⟩
                  else
                    ⟨1,10,7,7,rfl⟩
              else
                if i < 309 then
                  ⟨1,10,8,6,rfl⟩
                else
                  if i < 310 then
                    ⟨1,10,9,5,rfl⟩
                  else
                    ⟨1,10,10,4,rfl⟩
            else
              if i < 314 then
                if i < 312 then
                  ⟨1,10,11,3,rfl⟩
                else
                  if i < 313 then
                    ⟨1,11,3,10,rfl⟩
                  else
                    ⟨1,11,4,9,rfl⟩
              else
                if i < 315 then
                  ⟨1,11,5,8,rfl⟩
                else
                  if i < 316 then
                    ⟨1,11,6,7,rfl⟩
                  else
                    ⟨1,11,7,6,rfl⟩
        else
          if i < 329 then
            if i < 323 then
              if i < 320 then
                if i < 318 then
                  ⟨1,11,8,5,rfl⟩
                else
                  if i < 319 then
                    ⟨1,11,9,4,rfl⟩
                  else
                    ⟨1,11,10,3,rfl⟩
              else
                if i < 321 then
                  ⟨1,12,4,8,rfl⟩
                else
                  if i < 322 then
                    ⟨1,12,5,7,rfl⟩
                  else
                    ⟨1,12,6,6,rfl⟩
            else
              if i < 326 then
                if i < 324 then
                  ⟨1,12,7,5,rfl⟩
                else
                  if i < 325 then
                    ⟨1,12,8,4,rfl⟩
                  else
                    ⟨1,13,3,8,rfl⟩
              else
                if i < 327 then
                  ⟨1,13,4,7,rfl⟩
                else
                  if i < 328 then
                    ⟨1,13,5,6,rfl⟩
                  else
                    ⟨1,13,6,5,rfl⟩
          else
            if i < 335 then
              if i < 332 then
                if i < 330 then
                  ⟨1,13,7,4,rfl⟩
                else
                  if i < 331 then
                    ⟨1,14,4,6,rfl⟩
                  else
                    ⟨1,14,5,5,rfl⟩
              else
                if i < 333 then
                  ⟨1,14,6,4,rfl⟩
                else
                  if i < 334 then
                    ⟨1,15,4,5,rfl⟩
                  else
                    ⟨2,5,3,15,rfl⟩
            else
              if i < 338 then
                if i < 336 then
                  ⟨2,5,4,14,rfl⟩
                else
                  if i < 337 then
                    ⟨2,5,5,13,rfl⟩
                  else
                    ⟨2,5,6,12,rfl⟩
              else
                if i < 340 then
                  if i < 339 then
                    ⟨2,5,7,11,rfl⟩
                  else
                    ⟨2,5,8,10,rfl⟩
                else
                  if i < 341 then
                    ⟨2,5,9,9,rfl⟩
                  else
                    ⟨2,5,10,8,rfl⟩
      else
        if i < 366 then
          if i < 354 then
            if i < 348 then
              if i < 345 then
                if i < 343 then
                  ⟨2,5,11,7,rfl⟩
                else
                  if i < 344 then
                    ⟨2,5,12,6,rfl⟩
                  else
                    ⟨2,5,13,5,rfl⟩
              else
                if i < 346 then
                  ⟨2,6,4,13,rfl⟩
                else
                  if i < 347 then
                    ⟨2,6,5,12,rfl⟩
                  else
                    ⟨2,6,6,11,rfl⟩
            else
              if i < 351 then
                if i < 349 then
                  ⟨2,6,7,10,rfl⟩
                else
                  if i < 350 then
                    ⟨2,6,8,9,rfl⟩
                  else
                    ⟨2,6,9,8,rfl⟩
              else
                if i < 352 then
                  ⟨2,6,10,7,rfl⟩
                else
                  if i < 353 then
                    ⟨2,6,11,6,rfl⟩
                  else
                    ⟨2,6,12,5,rfl⟩
          else
            if i < 360 then
              if i < 357 then
                if i < 355 then
                  ⟨2,7,4,12,rfl⟩
                else
                  if i < 356 then
                    ⟨2,7,5,11,rfl⟩
                  else
                    ⟨2,7,6,10,rfl⟩
              else
                if i < 358 then
                  ⟨2,7,7,9,rfl⟩
                else
                  if i < 359 then
                    ⟨2,7,8,8,rfl⟩
                  else
                    ⟨2,7,9,7,rfl⟩
            else
              if i < 363 then
                if i < 361 then
                  ⟨2,7,10,6,rfl⟩
                else
                  if i < 362 then
                    ⟨2,7,11,5,rfl⟩
                  else
                    ⟨2,7,12,4,rfl⟩
              else
                if i < 364 then
                  ⟨2,8,4,11,rfl⟩
                else
                  if i < 365 then
                    ⟨2,8,5,10,rfl⟩
                  else
                    ⟨2,8,6,9,rfl⟩
        else
          if i < 378 then
            if i < 372 then
              if i < 369 then
                if i < 367 then
                  ⟨2,8,7,8,rfl⟩
                else
                  if i < 368 then
                    ⟨2,8,8,7,rfl⟩
                  else
                    ⟨2,8,9,6,rfl⟩
              else
                if i < 370 then
                  ⟨2,8,10,5,rfl⟩
                else
                  if i < 371 then
                    ⟨2,9,4,10,rfl⟩
                  else
                    ⟨2,9,5,9,rfl⟩
            else
              if i < 375 then
                if i < 373 then
                  ⟨2,9,6,8,rfl⟩
                else
                  if i < 374 then
                    ⟨2,9,7,7,rfl⟩
                  else
                    ⟨2,9,8,6,rfl⟩
              else
                if i < 376 then
                  ⟨2,9,9,5,rfl⟩
                else
                  if i < 377 then
                    ⟨2,9,10,4,rfl⟩
                  else
                    ⟨2,10,4,9,rfl⟩
          else
            if i < 384 then
              if i < 381 then
                if i < 379 then
                  ⟨2,10,5,8,rfl⟩
                else
                  if i < 380 then
                    ⟨2,10,6,7,rfl⟩
                  else
                    ⟨2,10,7,6,rfl⟩
              else
                if i < 382 then
                  ⟨2,10,8,5,rfl⟩
                else
                  if i < 383 then
                    ⟨2,10,9,4,rfl⟩
                  else
                    ⟨2,11,5,7,rfl⟩
            else
              if i < 387 then
                if i < 385 then
                  ⟨2,11,6,6,rfl⟩
                else
                  if i < 386 then
                    ⟨2,11,7,5,rfl⟩
                  else
                    ⟨2,12,4,7,rfl⟩
              else
                if i < 389 then
                  if i < 388 then
                    ⟨3,7,6,9,rfl⟩
                  else
                    ⟨3,7,7,8,rfl⟩
                else
                  if i < 390 then
                    ⟨3,7,8,7,rfl⟩
                  else
                    ⟨3,7,9,6,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 19 then
    if a < 15 then
      if a < 13 then
        0x0
      else
        if a < 14 then
          if b < 8 then
            if b < 6 then
              if b < 1 then
                if c < 12 then
                  0x0
                else
                  0x289e24b3a4f2ec1272000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x0
            else
              if b < 7 then
                if c < 4 then
                  if c < 2 then
                    0x0
                  else
                    if c < 3 then
                      0x4dc0c594c65d521caa96a7e00394e25323026a924351ca24ef4a069096d580c211901965698185d540403993590a2e3068904aea8a67b156ee902950425ba095d415902423aea1882451e28e8641c59a4d64e008ea15f91784887499c1f3276d273b5934f2324395407aa3faf765bd0d3168d1718402680e33c5150e09653879f6a49480ace4f15af5d5c064f68b318a27068b2c9cd9d6c11a6b7465d2e35c523f32e3c6579e05225974a2d7b03d9d7a5420582dc70ec1fc1bd292bb0d0cf09775069d02524aa20097583056fd84c245bf741aa1328441183cf0e3a8c3411864d62420e2c33a453801e8010390940ecd9909e62a2d25259988d4422eea1b3bceaa814165ba48a0565f732a9421865ba39715060ae36438af29432435555d046ac908e26ebf6c287d926602d74f66c1818f0c2c501cfa85f5df41b53efe06e727577ac9039940a8847b708a0af0eedf544904c87516aa
                    else
                      0xe607b4759c51224e8f3321eb42804bb29cb0c468119e805f0e7bb4d1e9df28cc2501a0a9958d7008d736915268c4089a748e2f08e819d9422f2fb6c6fce862148225117af991a74902f2fb3283d94408b9716a30acb7a9385aa544588baaa43d298f67420735791033d5911918e30369e54ba9090afb88a10404ba907448a71a800a95d6b66ab10b6d0ab4e32ade70b5daa0346901653869138e681f0e62d277adacb85c4ce808abe0b9520c29b18d9fc096b1b9fb2981163d4d7819888e5e44d051e22de3be34c17509c0a7200448f1380307ca0b12439a425bc23f39ce0aab87130ecd9170405dd215355b84129edc826069d771591f9d1458e892a1c929794ab02d50507d28025900ed0c62f838126cefa236dd4d362a25c624912367a894b90f10cc32a5ae2d34b12013691e3647820aca348a804cd50352cd23ad40b1f5c9d68da79326eb26c18088781c59bac79c857cec4b5
                else
                  if c < 5 then
                    0x252b27496fd48299fc106f6238b54301b08ac4ad0e78da6b9314b09aca327a4ea7453a3cf973cbec0f2d2c624bd29b30468c80b358263932b14898e4af58aab6f9648110866c01a8270bc0b0733df9944d54cf80e83887f5004366f1c0066d551262c688f8271d12161a5232e492d18e65f8c362aeacb47ed0f2e4a10b2885acb929db2fb6e21954c9838274a99155b36adb70f1133be697aab0e2a379c0a29900448019c9079b8d4da9d9ef04bf077575eab391c415781c76d743324336dd91ed9394014950f375c7dc92662d3342630753761867d5c91f5356010bce1ed0662c595212c4157ae82d922d1e2c76a42b30f1d3977d0cfbc494535e11788b510ca4988624c3647689dbb672bc8223d8deba36fb4291955726cacc062581ae0ab1300b2fa2419232fab129e4d55e3970d2c0e2998217025875692f6c2a08f3932dd30a4228d94ba0b14951c803f69d330220d34493679f
                  else
                    if c < 6 then
                      0x1d5ae35187b91e7d6d52f72b8dc16e540b62efcb3522bba5209247af4008c5405a30ba9a82f3e6ed8944742be5c85c9f4c84a53870e85a6d248b78669753731e91f7d2659657351ba4505ac606706c072967d0430049e9202b2f8afe5de012501680998933a0aca3bc8a78cb4554376ebd2c0a2064c880f1202ba68e0a727cbcb229645aa77102f7879fd02cd821d2f205913764c260cc8d500554390183a0a85c8c39b255698505102b0b2367c7ae3a9993512d816b0a80d7805d2b18f5abd7a20298751dc54661431228804be50bab81274a52c6641f3db8a968a86d85135e5e8db135694f510182c22b09c839321585d1e222b722eb4217e4536e988a6532833f1512c4b64307034429d059a111ac06743d814ac7e08efd4d91d29526c0ccf089c357498ae2554b90aa39bc1cc5462845a908b0b877750c0f2d545041d557d10d58b94448c94a1e46eba7a907419e34a863ea6748
                    else
                      0x146ed95ce9e8f3359eb92a5566046365834ecd2876d2ce816a950121ec801a451e4582c919c4796aa17b2d82543c380d474c92e02538d000434c39128120ab0a0a825cdca9100b97cf41195112815e1b6f3579a5a2a72e1b68a2b135079e74a18dc8b660ceb0782979c9560804cea006288dac56da799b552a809a0509ab4363523f3621a2679c2022a8e98a03165868d5b51a12811c84207b544a51c2be798976209c90932801cbf01d99a2f693a4656d3abd226b18a00aaa11621599004b355f0405681804ccbd16244062531e3375dc01a3c043215650c9778ad64eac5330c80dce4c1d452b09a45c826a0b89d7a416390ad22a459955415d20a862448c174e79b86aa248a732dc68550c544a0ef280571c90ab1edc0a55670e3c65b82ba822bd34e58d51cd0b1a543839c5ed65c928cada8be464416b5a70b02384c8105b02238324111494851b60aecaae540ac58827602e4223a
              else
                if c < 3 then
                  if c < 1 then
                    0x60821382213b6b153810770ea046005bf1296750be8808b505d84bb370d2911449d4b6fd49016620c594a22a6c15d8c5614d35fa909e529cbaf473244198b4462c363308479a585bc10b5c4c6701ea06a045ba3b0ef2e12b0ea0b310bb37c2550ca274cca9b1d75a38ac9afa002222540891d472cd8a14083a8b1806992ea9d4d64f97546cca62bae09198027cf403f29288b51a24a88b59de9f0929554804a9a72cd2a1cf5e2e4044a4f8a3600140fd693a0685bc60deb85a1646d096404a220ed44f512e2560d2ed388612a391521941a520b5bb69490d79357a894c0c4d84344b58781c46375611b7b086537c2472e4c259c502b14321c04ddf0c3d8566aae9a87d18133a650418454c8105ed47ae3219dcd9f2560c994003c0f057901728b45b87ee131c693c4393815d402cdce5aad2a2882272f24b90be9ec6681b64a53d0ee0e3a2e1d3c518cc75ab145e4282869cf437aa13
                  else
                    if c < 2 then
                      0x14d4ad38bd256c1097995eeaf95129065f2578101143d5cb4a5099d121874b656e185848ea1466783390745dbd72da8a85274ec9a6d61b4ad6aa007019948377130aa75ec43b930e0b6d02c90a2b5eca9f4208db6b05b236a87df26f8caf207aa48285172b84a594bbc9e0be82ad0864026f3c16ed8ae5c8ac1f3f4233713714d95474fc60b16fa2450ae0d4a84c8390c84392c694830a0da4696281863a844941ee8731b74ae42894e78c56cd2a2052c53a3a40f53068d7b31a348bc3e19a9236356af786e88801360c14ed2b9890651c8ae2d5071ed2a979a317a188ea62288b9e22a3413bd34568b9a366c588101330882959d33097c69d79d1b9d1a223a854e5a592498f6475b285f78ca9755eab06e1d63a9d79800b8f97820c40ba58f567a11745f9746828be98de8a49cdd42aae25544195190320fac44887ce2d824a2511d744bd0866cdc08a9f84c0047cbb6897d68a446a5
                    else
                      0x5cb2387ae28343419c2051d1c6a92f48767add9235944b96f24b9aea8ec5820192799199da586a58714011acb69991d0742b8c03253c3749c60bbada48e260eadd4e3ef1008b0daea52c9a818b24334152ad28b059d98748ba47a15f1dad0a48884129897288a0330f5428805d92f692ad92ab4a32b466c3d93cf2a99726ebd47a18560b0f1adc76b9e4d8cc9d29135afbd866aca334315b8564e0b060e944f146a19c5a0411f016a62a1a10f11632e1d81eedc587062ea45828ab63c79ca97c80c4b351ead84f609bc122da0f7014b9440bda18480c62c80f45834e21a9a4ee69574124acb2a1c5df977245d62bd2344026c3e15366047f305a08835e5bb6b0188941c1db207d03eb3694ad348eade66ac084a50c10d3726719a37e4557336233980639004d405a9c0c706b93c6064ec90bb9b10d1ebb081a38a9640abd184934954104390e0bcb8aa0c1b01d913ae4d6b0695015a
                else
                  if c < 4 then
                    0xd2a541049115bf4144f232202d5f7478bb0e4c847c81348133d8cc3d080d085611ad2f3a05b0639f371aa0e2f610d0c21926c3297713428378dd70a9a55a8a76a323c060e064f8c956e2ae3d52940b95982221888140e5d7a6268359f34bcd4a58bf68baa80d26c4bea8a18281a64c88a5ed65b696426624f598e2e4056d6132000492b738a5b43767d4b86d146cc1ad5c3610099155b46fb943000567b5a24f1c7e80f3c0c9ac3b0428390ded977d559497eeeb32b446bc12a361d3aebc0d56ac9d1389194da40c44227a9c0543e8255b269e7b30afa2d74436651a144ea71c156be230ce98773d61da6469309441cbc76db0193b726149c052c816091065958b609cf01b05ecce1eb0d65050f2138f1372729a055858261472e2b21c9404829ce94653367ce0d554c4542b546d182265a3ce9601ecd8468db474e56da2244a980ef090a109ac267f313023cec945b86c6853f6643e
                  else
                    if c < 5 then
                      0x12e287693094bb0148c3b5445371082d98b4e0ec382e5c28b230d2926e4b099ea279a4e4852aa555b800224dac3c1c5958b64b1e2c7574557653a46416b5e72f575e795aa4972b8490a10ac525c7c69e78260a78884fab6cbe427265ad1524b703e9290b4733519bd0099bbd406883b8ce9bb60b3a95f80a4109474e9c54219b9e80a8481212d115636d4833e1a65e6d007cd36dd744561ca151edaa8f0601d014c48354b71c11a720105d111cf0262801891d38332b018f2d4f487352016f101ada4d4291e1a42008d1415640b8b93c290937581b928ed04a82a4022849143bf510355ca89b6bd019239a0935fb8f94b47f2475334f81ad9e7db8176f7023623ceb1396d7393ada5cc6d0529774b43115c6c4251cc9c197201e49314d75f99196837309d39882863453804a510ca696b20d4c314047a90966f0866751517260f33a8058354294aa4688a454b47ef83ae3c88aa83a903
                    else
                      0xdaa0d87457010a8aecd8e3813b9d82737444a137832c9b1182608f9a65a0c3a95f45441a953b848f99833254aa22dc99729c20b908dba19622a8926c41d346eac263e558ce52b8a3e9f01e8a3e1edd939689146aa9b4cb732d22beb4503b6ea922312c89c831251f4335db88c484d048ca3cf4a4efaf2a4dc52a3345999ab61a74d51b4f91463936129bb75074c37b4a4cc702c0d212f5949f87685c13a41fdf0051aba6ad92ae4874a93acc52d81a5ac1f9061103337a98356d032fab4154b0b2619e673a7203ed5a41203ebd57eada35baee697089af4a940e98184d5d0a081d28217243b0090c5155c18b46b115fbc272dcb928e562e6c29b9702197946d1cb5ba122a3b1c82549622164668a0d810ce94ca0eda738a94e356845445624211a95f111b59c6dbc42a46b3f3ec6908182add85698497341965a4959a4894c054f5f4c334b74d7831d805a23269f098a8c9da2002804
          else
            if b < 10 then
              if b < 9 then
                if c < 2 then
                  if c < 1 then
                    0xf669d4d5edc01359f4530b05b7630d72f86ec08e2e29faa6c64ad25cd1aa08b0c31181259cb8c960af59795df68e295324118c614918b66ec9e8e3e962979474003b90dea974c9e241d204525f5de93129e327be996ac3ec4583321cc4a6b460c8b6d09d89039b47028e13e602082f05026c64541840a6815bb7b19d20a72a8a612cabbf929d93379113dc6e7581c0f28c53be1578c785c553247588b2a7d9dda51edc01f4a5223cb0f4d2b6a83c1076b0f8381e0178b459d577668c9744443a47c6111d12b5f98099ccbe2cd8445069240acc65c536aaca947f05ba418a5b1d799059b15e451c163a2187e397147ce9e26ba3c15ca8b374a056b07a2ad881a56e928a50bd0b65c94a950c515af08e53c064f2e1a40f8fbb3dd8da026a0d1928a080e855843d60d8e531290d388c9dc2b01c2410ba7b15264745029dc8f789d7a4990d995884e5332301caba8aa898ae3d5964e11927
                  else
                    0x175b84446cdb779262828c25a2c6d2e5506d59509bf04acdb0953bc0865eb57ea1f2b5d4ca1a7652f26aae4e1e861a917be594441ac6d9f883e3195c12c34446aa93675b01a3d5ea3a065aad92b28ab3062911d5b51138b51435636b0227a92a757305c31d42eeed48f7c40616dc4a17a501b232b404d4efabc544be00827060822d1223556b5b07b886a2d3131eb000a838240121820d51a326a84a9f2ae879d80aa0b8203d52c9b3061da56cb15309ed496801d5ec07af3a7646dbd201004aa94cf09808258e636459c48bddd82510fa84436cdf4a7e61e0b35a1a8aaaa22093834c225b02b34a5e34a114a32c0828460c0a0a284796de1f822a54cf23cb2d54058752adbc60cc4bb2cf8c115100213408619b9ee524a5f306c216715471ec47be1cc6c8f946168702e8d9f301e2861036d1e46c6e1e9a1db4e576591e10209c7576c7807e6911b5001a48a90aedabb149944926455
                else
                  if c < 3 then
                    0x1874c2a0c1194776704b14c1947ec523628863543f80813ab19ecd0d3ab0c3929f39a6da3d326d64c01f39e9b02e81b4be956df35142958edcd5e9750e1a2700f909aed13d728da512f16f082b6172eb970b9903252b425644105674d3d3ab2a282e00a586d795825c826115a35fd27345ac654596d6a40cf4bb11af834ac2b5168dcd3982586396cf491854e875d0b70238ae829930862eb51e34726b64ac4d5260b49ab82119609a7dc527c4355579e25446a6191ebee2826d4cc552e1229550a6daac82b999919a2648a8d0b72a579c8f1c7317cd66981afe5c16860b0bb0e2fc4432ea2796be64b806a6d32324a26767649f5b00e274f06e09133ecdabb3e35c78562897ac8ba96d3e6329ed21076b186333108c9b82e4b905f726318b5c21f42468292f3c691b2a9e0d50b2ed9075a5b68539d20667c51578e4bc2232ae40561dcdb00b08cc726d23368e63ce75423452476c10
                  else
                    if c < 4 then
                      0xbef1e00a9c43b61a0480e9539066a69b106c298454eaacf667cc5562bccc31375339395dd5d32fac5d4f6961a2420d4cb24c5aaa83e8bda33ef10717a8821416d9986b915a0f80fa18e4c0028abefbf12817a49a5c7bf92d0c812905e529930f2b2e6a1b26ab66981c1e5be5ea15a6115dbdd0aae72eb67949d705418d0c070092c6574460e45b28239e329a85721a5102031a6a00ec17051d26a954a3649fb1182131887503b999345c3a085c5f6c8d2c54644d0da538eb58764701530642886509c0936d25daa15f40184ee4259327600c62a3a7949caf35018c5a832a449740f3240e88a908f8453a2ee151a4ea0b453558cf9e151d3a072a1fa6b441387265976e0d79a0e7e0281619e818eae9a50b016ce7d685dda27e73fba8dfad190c4a83d52822563d09e5e81281bb4e7d74c6d01a7721822ad1aa2bb056da5b69e40b54e9c33592c64328de0111b7810db110839b422d28
                    else
                      0x2a8d1a6fa3251a42a344edd5437916832ba9aadf48e91510c6c259570f02460d593abafa6310475bd3a4caad343116019248bb08a40b8614a1592b90d856917a815793452476e88c574b8e153265e140a654a3804100db23c511895d8af86781dc6e8d8316310dd8630ca3e8a3d04d4afebaf1c7574dbb2e30a6e00fc58cca4a14144f2287166bc4e253881818cdf28c2edc50d0381424803920f25a69b0250cb8f5414840c60e351e1a779501d905220142c2213d5c6a8307ab1643553df176e701961c25b17486692f1a3183036d46a76e4d1caaca961810aae60985ce177e9d116921435d1e505171a58c0c86ddcde1881f14707d28488b0a945b664a216d618d166952f3752d43720470e917e9abb8451c1a84100f0c50b57970c759bf706554c705258a829821d102608e5ca45b144ab402210438c6cd833604697b2f1e1f82a1ca77b6c20b6b507469a7598b9c66eb9445db8e
              else
                if c < 2 then
                  if c < 1 then
                    0x1790d578c49947481dc3c15a746b05a421b53c854a4a5a00a4a65a9aee41de6248b3917283de571405618dc5252e71be06268d45746af230520d127215b56ae2165a8e4e32d5634b4e0d6adab76f5f5c36519b6b27511ab0cd20e313df5c5ca6b5aa81e04a5d7ce50ae76d3b917d19716f4e27991a1d8766a352b528d128b056877ed9b4a948ac547ed57261c7524abad69c7a52a483973079a2adc3abaf098d4b2062e0166f0496f21eab851c55494be11e0f28b9e0c1c5c46cc60d66f3e508a20408d0455c4b513b01eae6ec25a331b089e85e9d6a8ed336e14f440c46bb9156d725046a08f14d0eda62c50814946918aa16d985d01ab670466ce1c658464942f808cee741a34a4d64f5cadf9ecc6968894660b4bab8784fcc4a223158158392a518c438b52d18377b62e2c7f5e24f603033cb912aa170b4b048ce2c41a25d3b10a696399f087e02ee2c9d08b1f1e5e32098c022217
                  else
                    0xeeb152931abb81285bd117a3380b096cab6b0923b43163d7d2e2c894411bd98fde8c6ab014648a4f302d314141f5d05f8498a3562618d7830d1c652ed136b63d38c8e2a63abf7ee1cb34839c93593aa9c4684c8ab68127a3df946d8055828781379408b3820f8b9f302aaaa4ee2dc4a33a5dd2c8ecac3b592539b80b01b45254524890354926032024ad256a85d96b1466b076d4a9eac1008b0b06cc6bae57da734285328ad15b8b2aad33e5e8d6352cf21616deb6616a085911d23b884091e9078329ba6670ca076eb7ac610cf7567045212479026b824a4a6484e6f58f5f77163084f42f4c2578bbaa4ad05c8aa001f36e6c82765d1ac233cd8aa780eceb88452464b175d582c3174c3ca339c294159afeab4965dcb42a6c6548c3c1d2567a4323b82d4c56c41191a460bb66d6ccf69787b98828e38849e7ce78188c1474285daa8e0507820d4710bd65826fa42292b5e2e305cbc8
                else
                  if c < 3 then
                    0x8d2b84ace5ba72483c474e4d9aa27ae913d12439244019da88910d889d980016c343a0e46acb2f5dc5694094694f195003810211a404113934a41bc56b01817640b7368d374e66ac86c76229200081bb4615038501c97677a4285770d500e0dd04b94598894444a728f2d97412acd9565944f2946b30384a659661635852859241d001163b081591cea6a99d095148b157088a79225014e24d7a6ec48472c990862d0d8303a10e2f1dc86b6dc389af71c23bc5ded2125e38b421a40948507380679cd3a53898f0841abb850660392c05067320c07a53181494e103b325af217cd4add81764c6b2708b497101196aa26949b6450aa6800d77c95901147c953249aad7351970386a84b61a2df31ac9a9d336ed237851e41444fa19b82f65d37a5523e1d59846aaee15334fa43b6c6ada8635aa57a540ed188a1490646ecc75b052841066488b26a2b8b50b00ab83642320fea0b3d829b4
                  else
                    0x1813c9562dec4a9205384686e9173140ce5111f222a4c0a8487e31a1b6a4af9e49e27a13554532309c56e78b977b2e4586b210a28c5a05d748a8192772d8fa0e1606ba80fad87386c0ac007a2260c10072c49c398f4ecd1154f29296401c767ac2986ca25f2480dd06ef4c3867155288688856bf35bcf7b30f041b217878c7a48e02ad1a0ac528a3948e028917e65abb052a40576c3ab516e8c5a519c29024194aa8c35da0ace429e218993a8645cb69551b731599dacc28c4153872ba910e560361cd13b55aac6e1a8aa5c0c4576acd94db230e47a6df01240ea43e22e98de4b56789276554bad5870da16230b2052ab9507a5a4943cba70d50d22a25928c43016019b29902309eab790330018438603ad2411a4f2e005bf4471e5ac805874717ab46a5fd38b16e41785634c6f0e50e024463c55183d7b572bcf784c658385172331669579c59d42b8300bdb49949e1ecca209672283
            else
              if b < 11 then
                if c < 1 then
                  0x15168f214aea20486a808b629df736e9388ab682498e6faca28899b04303d966452414f14f821524d025a39d3c683dddf7a18bb95b18f1b54accd29b35baa4ced40fbe3662d5004a5a76f2b9f02bf016126409a3c39e049802654773891c983978b7f102a5be60d1a9b519915448e1912d1ea52c92f4c7f264091a5413988ee483ab2dcac32993ce8f6ed31a96538596f945762fd3817e4d9de034858e131c05e8305f5872d8b1a9960fbc04d60162c9ef9980bcd30841d796a432548634030d9079c4e0f6e03abeb4b6046847349929dc84c1c0cfc0097106490aada4d25a8122d0af2259b8a520ed0722befb49c70c522ea682f8d5e5d02cb08a3af5ab0a44da2cf86d168e28cd952451254c63724cba07549732ca115343d0b950fed5f8761c2e03484489a6ecd028ee5ba050a11d0c8dc98a0be71b7466eb91aa953d6c9992a3a86edd9d7e611ac26d5fa810a403c76e3bad54a9e
                else
                  if c < 2 then
                    0x91cb36b52d12a851237843a24277248a9768ed2b020c439133f0099e617302cb652e974c8361709e964cf13dfbd49db0181d6bc6650427b3188489f3570f12720af1511387745d826804e130638014b5a5d5a856f29c916ca35c10c6f937c6188fb87828dbae62c88ef80aa770d6db3ebd33e9d0503e946479f17011106d62f8b32c2b40bd7629dc01a9353776192740103b12501d615289aa5a86a8824f859910389bb308e5d392ea0ce121c2259d22f56a2101187f0e1b4095c0005000ca8689eb156cd9230af0a854360228b83508b7bb68d4d74e001963520ac442213b745c41c146553ab0021010d20085a7822d17c1512b0a42a2d56051382cc5e218018fd624a4cc00450b9372b1684be6d85e1c594a403750ab93318a18b61dbe34b1a6080296a598a5fdc84dc8892140dbeab19686322b02a421232a8e74f314a56dcc2e8439a105228f5012630b975a8b771ee5f4c36e8f
                  else
                    0xf14583b61133828055a56e68493e75100c074898b95918a54641d5bf0a734a254a82be014d46b68ddcbc157159646f01a24434e4b3a4b47e9ecdeb431e540400a160c29e899b6edd288d962930e879d594db1abd6871e9aee157aef95940e89bc713489b82004b91a04c980b096b1794658c1c0f0a454731f154c72cc8156631fc17578669818d1052c24975804cf67668cca2a1b2468fe5cf8216c9e12a9c2786fd4dcb874454422c28171824ba8f10e1b3c32b280c8654c4d21ea0b67478558ede398b086826691f133346448820005a3d4c49f6ce8c33282e5ac28f99864a7da277d7969d52e5e527659152144eeac440644a88991416b42ab67365cdea7128300d2af8a921988c2635f8170fe896484548622c0b2d86c57d7a679357c10a4b34cb67b78c1e95fa60cc3f8af1ecf7d51606724d38a057cd095478d9a0b2a82db6a4dc5a7641b70a18228466e9d67d322529706b59
              else
                if b < 12 then
                  if c < 1 then
                    0x14622fa570b110efabc55b364407130c9d945044844608019ad8e427e94b3f8206a5720927b954e832176c5d480491a2e277de4f5692aa135058b0250064f429eb2b6a647cfac0ec050edd6522a74d456902c82c16201b550c25924fe43088ec8c3aeb131e015d38b789daae113d61b897e35fa0e86068a0d79ab8e58315d6888622b888786e87c3b2415ac8cf619ab10d28c66286299e054232b04545ae1a2a9a220e439b313c136ada0db215e24b10c903540ea528aa8e4881012a8635e0b7375d3dbaed29493ec954c9ca95d472e4f0177065c1560c5ac3a5138560395132b750c140c012dacfcd3442f2d13843130f6a5de2941240200e09ec2734c6c93d10d20be7e89a5451e96a36a19476ee90a616ee92b8b2c8c2756d06a4ad623a66494586825df2090b937ee260200f4e57a110450676115a2a11baa430510f9960395a62c19363214d9926209004de55a941ef1638a6056
                  else
                    0xf293826c87591e5da0b94dda0b4842b9d12027d42452c8d5951dbd52d6a911120b04766c45940411cf4b28ecf4821248aed9caf60fe43e66e1624a68058466964a1a009e80bacd82ca64c40aa4807098ae20a946749bb95013b832e15b9be09d1bc0499121a06bd8a53dc9f69026bf27404213a241bb28f6683205a1df9f16d4b7ce65df0d69ed3beac99e496e7a19c3cca7bf50e4a5e316a5a0399a15e84587534601271199418a21220944048e4efdd369c52b8789527416c41ba91a4515200d9dd16f7871f194d4bd32b9f4d75665452299d113f0c51d8e8ae3c7a9c8600e480b33c72b847b362d664998cfba506193e1f01118e1d2fc11efa51a9a11d012074a0a8551c4499337427a680222954e22f9e495eb604a1434fb17831e1d1ec0553af2e0b5a82c4b0b800ea15e4d7de8691e290316d13270121592e8555a8cd51e736813d7d6ce36511695c775a9d2250e1b846d9644
                else
                  0x9627a83a6892870ac46b4b052668a8cc551eb5681541450700eb3361d857b6ea4554c417012d3299e90ad048171861a58b9fbc8a4dbbe4202a4c9c2c25b169c23a5b54c1b0ec8fd33eda7d13cb288110e03d70612281648525d882d6d0717d1c628b6f2d117e80b0454c381b4d91e8abdbbc8215f5b33554b3151049270ba499b75ad406d18c3160021d8a26281f066a5a8a958ecb0ce9ac84ae1842a8bac536af9108475d1276559130a2b128874340085cc42b54a7e72a18dc887acce95b20084d4642eb3d24259bf7f65acb2addcde99315b5873263b78696d782c10369745059006a20226d88a078154cf84dcc4e70bdc568360f357a85da51f0dabd666579114265d80ee52900b2d004a6159bd108642252d6484c1701211242d499d6d0b5c111c162adc84558dd73f3e08f1b0771d11b2f56a9533562966a9b3d2a861380d3561a2c54c412ecd73668a0dbd411ed43004a948
        else
          if b < 6 then
            if b < 3 then
              if b < 1 then
                if c < 6 then
                  if c < 3 then
                    if c < 1 then
                      0x1408c65121a081ef15149c6e28db95dbbb782d5ac6ae08d34af691783028184a2b05b637e2a8449a19a7ab97831e6c3aa0b41eb50a5681a3442d381881a4d9c9a9312931b305eaa2b940b1bc99268ddd9f7c8a50e99aad7f5df29157c723080974d9afd7b1a22e6ad081014d4e49b21b439c030531cc4a8f6b3a52b2e3ea299cc5b6e175c78e612f700c5da2c548b37504196a01a4dc81512dd2aa1733302e6b71b5a53bbd1aed20af5fcf64eeb4f3130a155e45e2a7920989182d19a8e787d17032c857e291c51362f0e7d2c114b2f0024ba22b837f292d6b309291b89cb2696c26a6861d5d366750b10eeaadeb3550dc6d622b541061ca72767161645837bc199b7016038d0058394ab052c62d1eddb972ec12a288d321a59c026c294b3054169f2c8af4618d4237c07559614825af1224f1d9314b20493d5cb8344aae533af941854747777513377706c9666ef0b0030787a41d843
                    else
                      if c < 2 then
                        0xb4e8f6955403ad74b897ae5aa938888189d4015f36493a736f93ba9f027a854b6f56128aa32749c92002498b5ae580bb2acab0f282208d52de0460ecefdd664af333315c18784dab014ad853610c5dd7a20a840c367053645d089aba6af8430edc6c108d9288072e7974b399362c247c7dd4e0f3af5620c8ec3b010f4f48962252845694b205b05925eb138d414373a5c737aeb25bb3b0d5b887455bb7528f1682c852a7b612d0ba72e5ec06da9e56150320c8db4aa445dca93563cab2c9db0b4b86d31f393d8336cc3650662501e4431b2e72ecd574702a44eefb532023956944dafb068209836e92ea94cbb83429e4936f2dc238aa407231e7870c56736889ef2324318b2232ea9eab1a61a6c0c1177a8675382a083bb14acaf192ad1f486de3bbe025b28b7cc4094823954b1963b187980689127970a405aa40409ab74e28324f495c31e02f075a741aa8f7401b274013552b88b7
                      else
                        0x5815678b21b765580173b76c1d60ae81700acbc8804c04b32d099530691430229e011cf855216c6130baa11ba860af570c3984226041009d799aa2c84aa234e9a5e56aae9d30703de36a499f60d02181e2179e6800ad3896145119701b4a2e9f094d465ca2f193550876f15a678e112f4d09b7c5c73830e64cf4f5e8c2911df3b682a99bba6db31a2fa0b06a9d21e9b0a7cb8694d9576d290fb4f658f76e9133111643c79046d2173d750380aedf164a9cc1c70285648150e2a86ba10e66d4a528421f9b7540e6095f2b130035f48be7e01a7ee9f2f08c4b442c72e00b949e452d4c256d0b465e0a0ab0d283c7910888c9248157382163980b48c2acd69a826246381cb28ba4a3c11e28384d14d4cf483ea2e103b654d59109013b9653cb211a39150d2f534d521d1a2eabcd1874b0ba854d16614e98b1ca028b1ab96b30c6578075208db06154312f191172c8464eb57ed534ece2bc
                  else
                    if c < 4 then
                      0xec80c090c2d4a282d9e457a624c00c20dbb1e4d568adc4f361d85508f16245f28c1d0b6eacf3e80ab12c11ec92945459897644d96f8b2797570109f705b6823200444b28c450d912382e41aa12e9f8f3f745b47c2220d555abc8564a63750b845f88e19e08174802931c30b0eba315a2fa86064719251a40758c1025b5be1ceccbe780262c791266446a4f8c4702487762a886b6429816133b5d004af4250695736c196a61d3ae0f65de0a319f496ef6f061aa6d27951465e6306c1272e5a0360e179f9a4a79f1e08fa1bb39ce048dd1178ce61811b0ec4b9f25255025c1062356d2b7d70db1a8360576269830a46268c8264e0d10e5222a4008a2aac65a430b138ebd554b9747e3080038c0c2000d4a296c4c25942c5b813092cb7119c434e89a14e7558c44250586126b5460429119ce9bdf1c2c926c04593a67803bf735a1b420196cb1ee66aa0000aa6a409e3d5d79e064adb05f
                    else
                      if c < 5 then
                        0x81ab76c61406b52a5810a45e4b96ee78f8c5ef9a94a0f85446ab57120dd57a8199d93e35c07a93e3225478ea98615bb6a12ee3eb6a830f62167cab0065aea47ec057ec9b8e93686d06f0dcbb48d472e6c942512e6aedbb719e4435056304258a0a160c030323134c0e3c60879116956af1283a235fd641524329472727788edddbec099a0e9101dac45d27a2cac9914fc1b23d289a13405a1748514316ec0145610c7232a65582832e3926a08a88185c2dd6d1253e6f741cf2e45c3a135064fbe7c0bbab287a87a3154a3472e1d121de2726b88a42b09c1223505cbb33a08048c9444489a6348eb414312ea3c59d45232ae56baa7c3438e3ae4e44ac6e91138cd6c466e23aebb5dd1f9812384aabda0574863d63aac58b54a5221880304a8b3df4b11706c99e164842c6a61a5806e420f663c096668d88d2ec07756e6da10a8ea661218561804dc8c1586a8962a2bb76d19d64979536
                      else
                        0xd16d098a984c48805864aed3063edb0229735098492ad51af49eb390ad84375357064d76c8f7d7901c7ef815508fd6a5b2123d0891cb0e20ec7ceb8184c344a9edf7904a2933080dd22eb0239d1511d0ada3cf64edf102365d4e1a584062069f460c5e152ad56db170844df2b188437d205b71ebdfd12e585d0b300abf3208f89be60fcb2080a2677384350b80aad4b4dd2a86908dab8cd6d62102884209288a6f5115e0b5e0a91d78b4f3e31b3039790b07aacad20d2ce16a41da1e309e1c844844cc6b6615c4000731074c65c42fa32c5180b9db691b9c206175e3eac2c67052eb48b089029382903466c3999085dc3503cd05a9191c2a8824486274f1c5044286970db039130bcd7cd22c826b11800c762c4a0f6986a2742b45ac20182b6aab41068b3d30b884e9c32fdb831868c8a594ada2511861cf5fb6302808a2f7e88b2c1a01068ae528b508d424f46dc4802e239164198e
                else
                  if c < 9 then
                    if c < 7 then
                      0x886ae0811d8e84ac8501a3485200eea0592c404142a55d19f787ae2f0ac5a8228718ba752991c6644e4e111016c568a8512d9284afd33b490d0209c5805562d929c5a55131a4cc15d7ca6d0a20370292a6c02dc1142523f00a8c3541943a740026ae745b92886d35a54df28933a092191c59e34daea93e656414096f40ad3cbada819350a2b62a851619a47909a07882679d5ec60deba3dd83151a2ad6e7cd396929bbb011a159b8a2f224d368200048f09726a216aaae7100af9644773a9c20e88a0d1480605805dae0ba60c3cb11e6a900ff03f1156d4f4c4e14d2e9830b7a80a484294d0bbc542d23c7cdb18a7595cb40003c26babac461a8a39175db75645c03b81043c58d10007112d4152e0f977144dd68a54504c0b05d25ca4f326d756d627087a27acc426bf207460cf488b4854136742d8aaaf300185960b5a351188ac044e2f009a6300e80d845616b367d5d0a25a4c002
                    else
                      if c < 8 then
                        0x178fb4ac94cc6911af4a3f225980f1575b8f1a500441e3b7331a834270d5184b6431158a45a31efdda150642479d6eac6bb20d244621ba78ae502c365c46010de498543849e79442479ecd44f262ee1584e6241500f03c2cf4491773085e32a08b07a2208146212246cc5a2d193d84c2530a387d5b03400b9bdd1d4dda20616432925150f6a185035002b5c11108df0eea557a462396b056dbfa4197325ad6f986ebeed026b0c8d8c6c231974453fa6d86cda30698c18bd2591edaf05b2027a080fc1b4376a51e726ec54142d39a403974d4c5cf980f7e6825c2910246aabcb8e0aa5f84125e09b3c14c96aaeb82208890615e8ce6ad92568c3efd240cdac54b35348014de4ca5390ca442904a68a602024953a1a2c80df6a18aa18a96830486c5d96c3af5e80e65259311f5386b568f6cd63281a4db5d17088ba56803b5a5022574c1aab048aea056cb0e0ab971e884f05e1796b18a1
                      else
                        0x94ab26d0cc0e6846e415e9dc5040c4b049b143d878ac8b24832f261e0a1607d1c2be1ec83d972fc7b6aa287237b702dea115ca05808d4973624343b1a1dbb406db97b1274d8b0004785165847254b84076cd3b651642a6162c9ab90ae9d4448b3236b8092182d90545515d618d594e9088ba80a3188054e83877741f9f3362940a472d5870a2353889c311096a45d171cbba8c8912006c9fb281410043d402256ce0a957f7d0560af06ba952a69882207c82166b2e366a2434efd8b566c57375f470427d467bc5748e960b329b2811ad844459a58a52c4ad4028856a855e9b96c2c848d15496b0aa4d7a32d7af6c2cd870e8d3ddae90649b8894c354cdbd36681594531a109525c6594624803798259d4315c3a2c6cc990964c4a1686521b252007ac7249c5f72eaa16697cca8a6914a032bcf0f594adb2a8e8a2eeeb203909d9ca349cdb61495c66c62a37a886f878cce68f7319748
                  else
                    if c < 10 then
                      0x16d3070cc890d8b3c6d78712b60440c7b59f5ea84a9011d200965be2ccafde2a649b7be1c4aab128d2874d0b4e4a90d153005ba164f1c8f7ed84446a6d0580488513315d2341a5095d59653979105b307ad690778fcc43b8590dc605e3af433a5df534e91855190c65f1521f1a66ed20e1173fbe15d981eca94d17389d950c83de36018139772541be9a72773562abbf695587562b10992db5bb6f2c423a424879efcecf6688c55955a90b82399da1c290bf06801be047e2c82eaee84be113312ac0a5a3155720745ad4a5eb00600a71fc3a485c4870f8e834560fad3726eb26e92f589ceab9e887034b636df508ad1a5c9ec0c912a0c936228ab43a62c1265036b85190d4bb9d6a502b8a002d4a02c0d78dd2c2272e0319809eb83b7294d934e28f0361d522e7e243571c784471004fbc34623a969dde8f34ec7556af1d89167047f01ba4392c62a80eefd53911c8e9b1a7495868b24
                    else
                      if c < 11 then
                        0x49559b9249b9533835b2164384acd9439b85d8a26354b92bed4cb06e8d6b9b4dc8a80e456a7844650d88e8542636aa3205347dc3eb6a467aed5303f783c6372921aa90469d7770a142c08f4c7e62daa3d75eaf294d116b30629d726c921bf69c9e8d798906d51a079ce0fb226d5dbca0a9c607268f062160b1d947852c446574abc92fdda602b302edcacc8e8165a3612019302984ea6e43599344d4e1975a10b2fa400180cf965e82a2e94aa95570bcd033ced8338d802a412acb4b052250ab1513319e522bea4fdc92551eddfbb0982f204094f77446be18ceda47cf9e10428a93680d272e251af83986d0d31f690c05a59ca290f108caec00379809fb86e9a7294ad14521d3c8968930550a761508c174051a8c8cbe302579758821d4a284013400da072b4db816835dbea60daad9d26a416f06a912c269b3bf586b42f22f051660fcb103e4c01f386912445d38317d6cd2439d06
                      else
                        0xf30598d5adcb29800a71b71e36221c0400142f1186c910728ce509132463fbe310b110cebae787d2a98a8a69d8ae68158a8ca8f59204568d60dd699186c470e07470289f2508d2a2c10e23b40e7ae143760a13214405778be6842b7921f55808d1b2f4dc808d13aa9ebd19740194971709a271e981183c799cf922aad97eea61e76fc7df38cd7286b4145ab2304a547118a6aa8e9de1f711d7167c41190405018031c2a284060428f1528beb611f3ac835f821dac0549d8c56d258cc7d75682364091e062d484852878222382cc8d528350b4230d46aa65c7d7e00f337970596beb8ebefea813702f875d61ebd38ac1cd42165b6925edafbac66364ca4b15920b0320361904a70931c2f55fb9614e9c39858ada22ad92bb9763c636f05063b247372576d14a0b89ad24b5a1a92a94da7c1a6931d543ce881d898bc8510218424cf38ca95f5d09539984b0009e3d2d096424b6a6846b6
              else
                if b < 2 then
                  if c < 5 then
                    if c < 2 then
                      if c < 1 then
                        0x10c4ab04c8d4ba9008a5609c2996c857ca9d7469872c1c9a4698e8d2e04d1865113015a713d75258e334cba7c40f748577aec29106e5ea79a859d50f68733bca6a147471a60a6f06d4a50e8282e0dfc01f3df9e904ead9ab7cc33ab4e089b3047a0454c99697111143844bd908f944c5ebe6bf0ade0c50085d9c2715288a4cd6a021114c8689159a45305d197426e02f0dfba567c9b7873169f26643c98324accba98a2c2c508566769f596d789aca7201601c141b7510de31775e9b93935d8476a58ac4718bb40505f116938e0d7a501bb4b36fb9296a4dd26ca3cda941fcd724daa88e92b3a6f0ef088889f546848aad8b5dac92e06a920cfe04b8456c2f9cd49a22100f82bb0679c244592978d9d4d38ca9ac0626d5aa81ccbcab007296b5d98b2934aac4eb57a72c3068f570c3901a0dba4835d980a535c4b1210896a6a23c96afea590831f26776675bb20c02d904d112830afbe
                      else
                        0xa5fc5701ee529c1e551613282388a96316891911576a1dd973eb366e0d2922c851c940eec0dbf76306bf59f5bb810b4d44eefca9b1cc343cae01f8f402b22ef5ab18eb840456d9982ac5a9c362ce0056c023df3f51842909401d126e7b6611604e5c1ac18349e903a712d413894c353e24711604abc16921f3544fec1982c84cf534429b0604f4660929b40814b919886a413ec0e4b5f008d84ebd0af86d92c37e123d6554e6da9331fda52584099301b48232c8023356310c079a851a02ada3956207a8a2b949a40ba97e4088abb682dfac7604832d9ca1110e09e2ae65b120799072270e0d048a9d661465903c51a315af8c39b25043c48dc322b319b88c039ea433557557af99111778240188c9555642cbb66da121b482ed5150d019635704b9c0ed327c32d31614c0c8735969e4c62f5546aca5880486a604b409ba474f100748f45ac34d545a3959200543468482f220154b29
                    else
                      if c < 3 then
                        0xb9eb7a9100b6b10a327862d5a588f55a6289a6345971ccd9614901b72c788b965eb74cf5b1ba600f007f82bdc4a71f39ba6d12e9722c9c0f1169e0a8ce2a1cea8c55c6c0136101f14a762dbc8cdcfa70a5ca25690a4288a5d75c553a141a6d92899d72a8922ddcba47130172cb5a3d863c4c422988a39ed5bc296ec217315d5da349d5866d26490256888c394103d11691010cf6bd1b6ea75d39208042ebcce09518f8c656c0a45e0d113271679f220519eb9752c47515b5c397e2284c740ab0f1a3bf192da9472ddc35276303ab6696b9b34011ea6d82a370e46c8b935d589870900421a5b321201559e092d57ec705d5a50338a52d3d8920441b3f5acc8166953a86c1d1e9492f3a3119e976aaaa378f3d6816e45cd84841a359abe9a927528bab8fd2ae771cd0caadad3c9a957816d7cb38878149fb06e659a80148e9940755061c1d47cdedd83628b8e97642aca4bf0033b01e60
                      else
                        if c < 4 then
                          0x5724c11a4ac609865a0e014ccbf3a4227a9a1b32f6a75e8b1cae08ef8003452e601995564f99729502692708549d9a59c91037a0ca39ca0fefd6b8ec00668d1889c0de6c22caa3876455a1baf528498f01e5f4740eb74e1174b66c9290447e2474a9594c56ae88f090449866b43c00488da73768fc27aa85017065815b34e225a5127266f55da8c06a1c4a54179cbb76abf576580fab408874c319cb50b419ba05aeb67a92c55a68c992560e330721a99b2ac228a22b12205cd98cf897d4221022c8d5e510b60a34fa28020fdb1354644984e0897c829e030942af10a10882285cc4447ce57ae2263a482d3b7b4311ca3b7dea442a1595331dad5b8dcf8022598b858053bb6168f33a278a9aa518c823376d605f1039eb6223cda95a8a92c91e4e992a1c474412d3b4212b8796d651bec8adb0b41d2f4cf4a96a27230c2c221962456a890a4e380663d52b3e42f8c5d3570590765c3
                        else
                          0x1011cf48158b16abaca7b0faf55081aa81100ef532a9138d0f788293f083df6e9255ebebc831a83ca3c967d4382976f9cae8950a803a90fc05969c64d5b9ea431ede1aa8dbb8ea1cb3b7411953376e478c641427962e550d252cd485999c8894138a520007992a7bd12ea7937004501390a15e0b0531d5ad5b3474cc42e9a1a43ba8b2342a7509a3b2520a2803d00b1d6898cc1381518a6d8954261939122ed9d6ed5ed47f286015030c9b4b146d8acecbb7a9730286c1ce9114894544a30139a51549094fc7020eaddc752295588c068d5428d9b9b8bc9a934c69d9140d90224088b06762eda2d32dc3848e584070ed1d28218836452637a68ec60b84958e0240d2c6d502958a4614a83413910e111b5427cca6be552a2822de1c6f7e299215aadab6e4ada9e5578e46c650abc35fd6094871fb65421d6692c4b772da8aa2415da8f563359725f3f434ef20a63ce0988a83b0628473e
                  else
                    if c < 8 then
                      if c < 6 then
                        0x1623ce3621f4a0f66b5d337838d4c690401359f5cb6c64c47e2a5d26d065458b4c35a4ee022b4f0c12c6ed408a66422485a8861e253c7059c01dd10f2c80e0cb61dba2c41d02f686342d25c8f94549313470b17641d9b566013945a0c70019520471205ea20e10baa2caeed354c2d286b3c3d9ad3899e647950560167c66e7e8835eb88a79740f036e25931731415a8a4d63c005131f10754910f1c6405965c819cb1c8c8090447c0669af0aa0d53254ae39430d4d72d21eae423701c84865d20c9dd315e42b2ec04992b9c996cb226cac62c249c1194e1baab41e4b403ddc916a45046179fa8666db947042f1b5ed610730650074f388b134453acb092dd15a824484451b191284798631230071707276f12d960498b27b845f4c52a1235553a687372ea5515040178d4288d1680ddf1962cd5bcfa5b84a7c1a20b1978d8e4ab9621705343e5c98e671cda875105576b1c8594c14c3b
                      else
                        if c < 7 then
                          0xf9e3dbca49b22671bc39e524980a96fb60324f0cbacd8ad2234403b8adb914e24cd2bb75f4f382ca9976ddf0e336cb4cbd210521509ee036268d454515dc72b49d285427deba589c53c95a5278a9588a824d89240ac567e8d05e14951b33cb8353a4567908c6ab0c3a4adc241457c54076c5a26bd69f7d4171d0d50ad5214c44c4b4cc9f474022774d6a1d2e5c6ba78284dc7679ccc54d29d386f5eb40f7c1249f6cb088c72f2d516412c2946c873032cd9b0eaf5544bc9b8210e986666dec4109c21c8696345708e7be8c9a80db2611b0710ae881c9d18238b84937571ecca446cb67d360919a8d4576e2243749513164d5c15960b40206c7cb3b5e181bf3e7a3c76f206b902ad30f22fa5da771539b06e0ba20041224ab4e39188b810e58408819d0253f2418bbbb43173a8138089aa282266a420131f2aa8584ce1c1132cf326c147063c6822d7cd54cb32ee039182da900aceda0
                        else
                          0x13acae449ce9a94a428f84c991a8e7ee4d264d8471b4e7309a52a45acb184e68c994b1d30cca9489cb41951dc52e46ea0785ded3a21ac189c965c31a8c552ac86f9438fce1978a8ba81a955861f5e80b417ea8840f96b459685156011d91b69088e7f06506b7505ca8c0e387988ced5ba92c2b9ef603985062434e6595ea28afbfb0d0751b1424af35266b6a3702d2b56dd4a0a015942a30dcdb22825188ee3d9766900e2f20a8d4c8812c852a23cb0770338a50f606a1263140ca5cf5500497992538ab690f8c1adebd23a561ab0e7e52260c245bac11d8c9c5433894c4d428ab625d3b305b81ed47981641c9faf5254844294c27e6e9208f299d474d2b006ca60de937639e935e4dc321da9392a4d371092220336e397b546d5f63089387054b15bc44ec0957c8490811f837652d957cb133a8484b046150991a71924460fac2386894da9449d9358908dd666d6916f813ac68a6632
                    else
                      if c < 9 then
                        0xde34b56d2d29bed233590d12b33f3a05b547698d2d6a8cfb4c1995bec2182aabdb10755453252d11432064d841eb8913a36d22396d1e181b1a4266c040118c06bbc749482f803d2c62015da093681ae050175aac00b047adc91a1ca0edd608e71c4f7234cac90033b2615ab1d29336c1708d742ca34b1ec959ca03892c96bcce02e397b2b5644b2b86015a12ccf0e6c556206832218474522724b8d353acc236a69a303aa1e458123678c83126cdb0acc1c5545c075acce81196554ab351aae7692b1289051bf3026535a2c11a16326a0ca084a4a2352d4a1c799126286b5e1831c11aecd0323c70035a1521bc515250a7f160998661b1d8eb56c5b6caa38312445c8eead36315cdc480f6edfa22cf2b274c38f6e32fc41f49d09b662dce4ed86607ebd9cf684060549292349c1639e2c66f98b2b88cf0546d20c12420f990700728f054c834d51972b492b00a5f1e16de01c89713b2
                      else
                        if c < 10 then
                          0x17a82486c663e1498fa080ce405bcc949104cac89ae5102e76e25b08c9698cb45d13d228d22f2aa2ea78aca3bf26059598f2664012f0e233058b1bbf6035a5751f512520eb278d16d38f52cc852803251c40b271d56b519a52d2eb60abb500c9cdf753c856bf5c99602e100b9e99113075e02ebc58093aa995c01a39f2d0d56db5a4e188e40d524291164327b60820b8b1f840e3ac2bbe6e7db75318b2301a1195ed6559288685952e015b1e99a992c145d97932f378a757bf0238f52b04a8d10838bd86ed94458836f8d2f31e4eacda22b8c76d89688c85c956860c8b2a49a2f4245b07283b538a92ce60c1b124a698172f348d08cb655040b20516975416734dc85a139bdac0a63b9a096d86a42a2826b74e409ac663a9f5e4158100b9d80113399b0e7244826f60b4a893910f05c18d685b26e61e4858a82dc3e58dd708b655c3240e851f2d83b37166400c9c75a0b7d95c6a062ac
                        else
                          0x6e9069c803238b644b7aefd61d4ea22b6b11ec2a15122b7444ac80b05a495653ac904164b56ac5aac1ba502564e568a89665886bb35fa63e0e0031679331417029a782002157752d19204bb860e82609c09daa198165e660868a28ded83075da547b16896097dcd9b0d8847755865968861208a96e2a3d20288a9316cd28dce4e72b40926209f3d0ec099d9b2548b32c62ad48f8436b95d14b116d2c0873d95b4f0c90a392128e514cd5aa318990ba09d85b102ec12d3458512e9485443ebdf5361c17540a002b668cd957823ccc00df4c8880c2abe30829a28c11f6eecd3d7a140884b4289446218d214e4e20194a5ae6ac2d15073871968d022767707c760d1c0b0b78ca5601d823c11dca13d223a89e656398760552acbca202ab8eb242143885a24b9fbb00cc1997d94422ad65a215654e3885dbcbee5e386ca6042669d4ca9830bcf96ac0a97a4e591bd568aab6ee8256c2c340
                else
                  if c < 5 then
                    if c < 2 then
                      if c < 1 then
                        0xc122b8545e33b11832bba987d9783aad37f1b01fb4460551d753a63450316ad4474d221020c1d4e82a9b5e404011d614ae86a177a026224c8eb3fba3dc16382aebea7765bd9f312bf90e569472e2b89664e98d1d25901624adb935815b8b6182439311e8b4f75c4168e52bc781aa14a122cab5d5639d4009db382eef606656e044e7d987381844c19790c08516c13be588269059d80004880a1f01189ab587995699818aad9888240162f2b65c2a7c6e0ab8b7502e7f09b8b5b6838a06ed2bb3c00ea59928659995ac201e1ce2d5e0a14d9242c20af580ba142a4587aee7cb7494e24404c4bc9b750d56cd29d64329dc56008f2f7af6f2a2d01ec1af303a33e768bfb928d449206f9f9f016905f788491cca3147315e286562ddf9c970176b35c5b1b403d864ddc1a3b1cb1a0ac5291585cb8112ba24aa84cb2332ac0189432e882c8628729188813c32b8410a8ea1ba382ae7c52ba3
                      else
                        0x32b882ca10a9ae4421d1c3aacb390a80316f498f096a7bd5c20934a08aa1d4c758c8574e0ba174c2094e3afd04a1c811aabc9316008620497585cc02d281005c91f610491d9cb070db8e0f2466ca11db32aeab8c842d9775110baaa9d5c8e1d4ad46f185c6f08e4d54b4b852c7e2a6a4d5805225802606f8d31b57858f0666313b048934810caac413ab2f0b64690307deab2b3edb1045a6380c54b274ca6a33b31a48691687bd4f2deaa8c2dc551ae952f5a1c9dcb8620040720c0aa008901903199e7916e0797388b80956f8ec178fce0a948250342441070934b7c9a127ac5d2288ac99ad8f66ad26b4ca8a4c08e48785cc567e786dd435233259818b05e7d9292ac9b51931278038d1a2f92c28c76851db118ac04cb4ea88d78329a6944cfd4bce9f0966ea5268a2c5389ed56839504622b68a9237944b9f3a18dbd48011139d3569100e47db8a654dd6a32b5ca4412357e6cbb9
                    else
                      if c < 3 then
                        0x1719518e8f00c4f14da13544c13512a3c42e0838503527002efcb46553daddb87db9fa692e56a560c9eb6680bb6e80bd0a6c0886967121452f60da78a1d234a8cbde7d69e3402c891cb09e7171eac40a76e094e9d70f0ba23858a25418d554146ca16de4960774f31b4dc5a1b1382b727589114d1065aa174dc5741222c985c85f9855420b514f539a62dab85697542cdcb2534f55123151d5762c2e95ab0432a832930a4804ad52321f5d453a12e0d0d4521e3aba41c768c2a43611f353481fb710d569ac88924f488a05336ebfb6d6d874e85ba666f66580328317b055bc3a801c899a65b4d09621272855c079c1d4083c9aea886c19433438b4c1f7a3c45b5acc08408accb036f527468b608038bbf7090a2a3d41f45634c7268b6cfc3a50d75cad224aa8ac00497285811132cc3d426e51aae092267ae188176262b32288c0b9f794aa1ea098ea06eb38b404200168420300b9b0f
                      else
                        if c < 4 then
                          0x7e90b7a51bb313114083d5c7353942a5319795d66eecdd8472978c3c60fdc5f2e8228ade095934508a12053d03774916b21971e8a1c155b4dc85b1d1ab3f087a70481269b5588c2c37615b9d76a092b6b3deca048615ab146d1063418ce26be73430b52bf0cc40606a61625117ccaa814d91f62ee12ba0c8b3410428ba454de608a925d824905ad761d6c6490d54984bc2d47531eb66c18a0c37166df9e69ba8c000fd088a4edc4a6203681511b34706227197c02c6a19c2aacb1c48b8cde542d7a6a0ae756835b51d865814c26b92a05f292aadc8569a5f23545d5b4a604eab520267d45281b13a7024c9a68672e88921d11337aef409b763852066e5421407ef8c693ddd41f68bd1027de0a76f01a7991d928282663f0ad24a2b2f8b3e6069645a3820d28478c5c06acca0676c85862ed0bc371dd8a2e74e0a63225cf3f38e8fa8c8f11ae7e460a864fc20aad51a49108a00c8d7de
                        else
                          0x80bc81841b4222885a834355414d0100e06041d8a9688523c15f3c2845c188801fcd4648e52584655faa320872b1a81c6e80c2914b2044671c607ba1562f5c3a2c9acb9d0176103ac830488eb6e66bc3872029909d84c3852490509ac183c60ddb7245592b6a20356b05692102aa4314e2488c1600bb022d88176f6ec9b89e2849f261ad5036017030823512b14c87054adc8c26eb01e8940d1e0151fbc5de9bb75dbd690d4e473cbaa32765aba81a52cbe50a56b9748644f4e315c354117493e6901cc0da08eb04302e017e85b0699646a561ed4433c3cd886e60e567a4321570e2228d4bb254fdfaf46e96b2786c35aaf2dd492f5292ca4b0e8c0c0184982d463e0c559b32a721ab19467ad62e221b36b8930972d4b3b675f2c772819d8a89c1b0a8303f7f1705a6a85e0f5d06cc416a2b8d8ab4fb394ec6ae62cacba3d587ad9f3619daab1fa55c1db854e46ddd949e45c3f7494a
                  else
                    if c < 7 then
                      if c < 6 then
                        0x19b47a2dca0f3f74455486150a3978dc970899c559095144b028b98610048ae1502a622ddaa8cd16ca2405c9b34e2e4d3f6a2529ced22c20deccd28d93be90cc4d55ead3980a9dbab7582448010530eacd8d1d5b3941f388a74f1a6d8519a7ef9684c084974ccba9037460d8a64cde14c6b2120e150849766d47814718a4c66bc7522ad2226ae3c88064087b09b230ec01af464819126c20abaed65289740a0b9a1a3c488214abb3693b40e7dc603710fad14f43a282e54de303c0d8488a704b29a7a900444b9783e6843180c95b004115a9385be0d320a54ce30584731c963ce1652b05e34649599430a38aa56e0921b90a53c40618e1c017e001969ed5918d182ea8017077ea27100105b432c792215121f102c520513049ecb8c415d5a6bcc328548aad30b8a2b7ad299d604a69812520e01a15a0d9a617b954f8e93107ee0a48c6283a6313234f50e84bc5c43a849694c2f15bd9
                      else
                        0x6c14222c59455c6af9977182c77d0c1263b1e55fa72625258685525c81b31b624d8e85104b0ba294059e8ab461e79e1cbc551b200c88d176e91312a0805b0ea45d2323aa5fa8ef05d6a18184655ef5434edc56acce3d9736dba86e890d1b11afb48a9d818a68833bbf31abf51723bd047c94eb1353b842bcca074cdb3912c935ac0168a760f45bc9d2ca3904e0a4ba0683bd128c7c17401dd3baa0d4136eec509d12710b091ea56012cb11620c9e2f702918954ab078bda1abe06c58686cc1c969aa3a04483981ac1eb550d613bb4c1358b6d5c494159c826e6a61d5ef704a164ae1fb4b54289102c1e6c897134808ab6862e12320053972e3d316a80dac788713bc1828286555238d40c289b6c3409ea581e220c515b8012de1a875145c315249172411a97d5029e12fab9e623cf55b036bc921605c492fed238f48fd9553ecd4a01045f777a89a6f5d7c52b2c14db23c1877916d4f
                    else
                      if c < 8 then
                        0x6a15eaf7c6416498400816c9db53763987b5822980a59112a6c3d7bc32626a94101c87161c149510a18875bd68e90025b7393a2b8246332531d8c1ed55015f65a0f0512c4566059ce6ea5fa9409a03748b0ad58c71cc6303a60c1f81f849d05da8597ca44604518dc106bb22d31e0564f49175490d5910302c99b2a0d3b97175a291c008076d322749e4481aa8f8c82bc19ba85264248b291032e8552a53ea314352cbb9e8e6472b79cd374f141c017cfc5b26159784580ad4f5d1da186edab8259c9d7eb1911a089458872c408396d9b238ae2973a61f9181395a3a21450fbb7dc0d96b4a338d41ac185545230c11e1a330d50054cc909109e8253e291098a3c55242c5a5c4f39f959c8c2c498f8424240dd86b04805b36655b2b51148b7538d16ac2e44abf0d9a95a78c87304e2074e461e0124e78790856230072db00661900aea420b82b1ec09432140a96203b5cdaf2792cca91
                      else
                        if c < 9 then
                          0xde43e6870ad80cd973a893ea566a7db5c0f35bd74a11b4c3d3822c7c2ca266e4dbb59d42a31a31cc460f0dc9636c8f1d1b4ce4231564db0146d023eb29b23ea5cb5240e8c130cc7b91c85538973df412ef9e53853d7ae05660309e42488a4a6ad490785976472b0648b13c6247031e3670f4e402819248180a54764c82986d2a15ca0200615ce54b560ec824246481845c25a805291a0b5239ae6a484b11e40272487a37b10aa4a7020893a500a464b0898170ee017760c8e6d745d13a32b3092d58405940e127874f8d737eba006f6cde8ab2cb276451bb9ae914866a58391034e31393aa3a76b50d34c1e2d1a2e61dd51655d12741f18a2e18156c59e898946d5f64626b96f508979e383b39750ca3aa546a57b19ca376edea93e98c3666b05175aa584136ed038323c05416be75f1026f190d15a520ec2401546480d7e0a08d80d490b353dc0134149da220af361041b83951d7d7
                        else
                          0x50590ae46f1e16ae7cb1a818080eb5620987212aa61ca513240e5b8b660b554e168eb4d12822d186d11aaae121af6c9d472e11f4c08020ac7534662a86174074a90c02519a02a51139e1ee385260d313e6e925573914c64080884a0d6b68a755919e9ddda221a18e47611c81e381337d4a4335b5a41536718d96478a577e62ba72d47030b44dd3732ea3b7b6c432dbd11eb5b8fdbd2421631c7a403ab5a60e5fbb4302698916ca27288889ac2b2e2925cb3071658d7a61537a6eac9e1a923a275593b6a61291d74241228730256bc46327510de0c18656a53d2074f6c98197336461eb691cd822264562e2614d242ce601afee3280904835af022bb5406960602ebc354e88b7850242b2997333948ca40876d2593602996ae04d23ca88d13a6972340d4a9b92cc34b7808dad293a3b47a0c4b25a0a217a415d24582049180f1b0404168adb2ada48b8d0f308104989721434a851692e
            else
              if b < 4 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x427bf9ced2d79f4e33c545e82cb4c85a63308024488e09e94397aa6504a91b402cd496c202a2c8192a43269a95025947b2e1852748188936809c92ee415e149eba026c8e46bcde28fbe984589d5d4059a04a928d7cdc3880a5219a20500807033d7ee9b43255e4ca4c5e35d533c101b856bd40031c9ec16a2d577192b1ad6533a726dd20a76eeca10e24c470d619f4ea05cfba7204288f99345d25dc3ae7d7cc80e21b856388c65ea0e58875098c85312b0357dca97701e8a64b638d770f038653c9de290e83886b9950bb00e167a850a12832dc072324d4ac1a90048e2cb82062ac9649c7d2a2a6db99436841ac65e39a2f2281a6fafa6b8be9d2512d23c0b3e04348761dd3c4903c669669d70810b94a9139a84b0dd534d8f47c16df53125edb05b5e02264c1e17930eda0269e7399141bbc55419c2806d98f9514691a480dc9129c84d26f271dbc0ef262271c1324f0451bc04cac
                    else
                      0x7192d555e9d172406183ecd716735db8a2e5a14f6b258285766fa95289dd7bc2df13a2d16a499621138cdc2b22248fca4e8e113c0dcc2f1ed94d60aad0cf1b806d3bcc25aa44ea2a206b258c2e32c1725017d0785e2493a4e1884ced932662d9d982808c76ebd6c43559b1c2485e196b0c327a5217a94f0d694582ef28074d1da711301c3292a0352dcdc6621ef34a58191005410177cadc2416b2c8a30a61120aaa816917800f305a8156b8242b9c9e91c4b293a06d42ea574e17b6691293786edab478b9ecb8a2a03548f4cc8616d0b65aad74526112c4be6911fb2b40a8bb4d4959e494468b54ea55a1cb1bb4ea3ce930580e40651164cad0c41616d5b2b598dc90f44356a942d51f04c9a425c95d4266fa262bcf9ba70472071548dc100afb9948add898fe42b85284125f45288317db8f6c2c82746d14a9276ad561aac8100a4a08150716c0487179f64391c2707070f0c5eb26
                  else
                    if c < 3 then
                      0x160b6062dc8893d1272a877cb86ae6c8052d68553895cb4510a07608169647b8f528e7b8072e64d922a656e520beb28002b3d2cda1562aa5750fb5087080d700018da221e1f86e08b679452247a40a194f6e6b74454da237512287d3449ab01d909662ee0322c844600f962320ec452ba796203951fc710627ac410ca4bacee6980c7e4cb88d1cab16b2f076ce2d5958fab00a76a18a2e9c712b2f4c18747d12eaa5a7205e9d828661490c8d0d6027271143605cdd8be9d82c8cc258983610c88ef8cd88f24a983562f55835910c5d3c4c781820374c9d6989952e3a3b0112490f0cd186e8892563303492416d39a89ea50f4635ea01674571158b206e1ba9393a9238d30c8ab09af157b0df3f5c0aa284324e21376e013342ea5b176665d4ae1c4b354ebb304dee4d0295c4b7230dbf58686433e552328b0a65b00769567465dc284ed6ce66590c7a7695cf7e3c6596890ac27ad49c9
                    else
                      0x1527ba4938bac96041b5523e4d22486003644c2009ce568680957d62c94dac0aa1be00382754bb7de9fbd0d89048a2e941ee94c5a0eed127d6695b3ebe595390a35c822f0495b26007296858cbac8ac2bec6086396b048486d60c2f6692e5052e4a6942d1771081ce1f741079a4a7a8af3303c6cb57ac7abab846206d5f2ce140d556c43e5a768257d565c4188872a304d842c0391c5be7d33b12f2a4fa0c2c2655822430118bc818926a706e631b950882d50ca55a36bd440009d24252fa4bb64f8bdf2128d8f76a304e5859c463430fc0aefdfd37804a494228fd445118bdbe6c7d6935005cbd7098705355d02d4699a2079c1a3c642921b3c1aa22e5345334aca3910ca9b0d1ee816ec102d5016f4994916147651800836183c4e29b974b185a61c3ae563091cd58eda89440c2dc898a9607267a0962b06730503a2009ae9cc9ac9c7576866f8620ee9bb8f6d75ca008a9e7b3d589
                else
                  if c < 6 then
                    if c < 5 then
                      0x15660a3e69857b126cb630f4b1a925d1b0a809a0bb67cc52636eecf90a0f0936c51da0779c872e0541f2a327a6715c3b098160a1749618e549860d22663b974beca122c561738d5d3724cdf011c1244f28ed203993489820b64ceba10fc4aace8bbaf18fd4109d698ae0ded834e523911654a27548b0d9ae84250869ca4a5141b94ebab3f4762e224c3c7250e2951d2525d899f7da89b16a108497eb3abc892ba74f471f249ea83125d3c3645d3438cb429b66f538d0edcba6586e3d76e9121e30aac4108e1f0d3e96f368314b47ac5db061831eb54291f04a8e01b812ca8d16d490584eb2b194e7901c66a025b3eb20cc28fc6a86d20f90268a43d08ba9d35ecc925320e71b60a0a0b72259578d29f980f69207731278abe7235b12a85de7d623823f40d859e117865148bb93d31182328980ca8d6a1e5a98ed0664e2a60ec904134818ae3060691a75aabd5828d3d23687550ae1e96
                    else
                      0x119b85605a6068c7661c9f3e23276d1a40bab1901193f04033309b5856c397715154578d91ce34aa016324d2b7526c4c2a231804305043b14b1a607b597194e1d52bb461fd20c7ab38222865d902d7cb506d2bdb45ed9204813d66aa45d6bf4daa4356262b09754257e9ae8a56a543717269d91e86d1ab309a411e69088b24ab43513df85224875a0b1d3c2206c32747704c22ee5c849006bcb4d82fbd944552c6ec122419669817aba66050088d4b901bb0bae199334fcdd680cd22a2ecac02bf15d8a870d5b9645de576a603cc60f5355981d5c94c15532084081e66b182150dc0ca0b69a864400e139cfdf516d1539d22de2a33b76e025939bc64250c8d12da99359191201c58320814844450eec130481a608d1090f82fd95520cc0c280089b2af469dc51653d7493551e3ae23c08835aa0364d01d9d0cbbabeb8b50552a4c4c0dc5361b3224d587a88c7518c8f026d91d20e43af
                  else
                    if c < 7 then
                      0x5973ab4688c47afe02e6c1871532654c5088ea3794bab29bf129df7c28cc70ee15de517d0a42a0940c0916f9726b9cd1402253b36cc94a6e3c9892b014be3d341d53958d351156edd0eae19c50c679b61326b7800d8df91260e0216ccb759109e020da4a94279c98020a6515439fca188192643454c30f68880b33c555be399056eb0fc73ade23f2355b27700c9b072a8555b4dd7a1aa645a7466cdde8d7a52264823019320c0baa25c200a19080acd913c928a04f402ac1b368a64444c6245457585a87645c8103162d96911e028d671601021c586522585ca80459b72d006ae184a39088bf5374fcb4902236b6447a384e89c41ee08165e19f9360fcd2e27647a13e22c2e29529159d32792902550e4c0a4237e240c918e56858522d423c8410e6a7292f888969355267b984c0fcc0064e490ebaedb2a60f56900f01d78363dabc5a7535af46802b0a58881299d880ac6507928a81
                    else
                      if c < 8 then
                        0x17ef4f7659216b825d3a2411647187d4db3a0071b43100a97835b0d113d8600ccd3a73cfa94cac466015ca9c81b71110e037c0514e56d2c3c7000732dee8cc14ee86bb0215a3510f899d25041bc90eb87c9a4a6010042762d96524e256394e7e50b912dc497659a0e4e69d24ab4e85cba947d72515dbf00367dc9c8c3842c0af326afeeb247052937d38a919101c2ba624e16c019fa988f7022473aab18ace25322563db3e81cbab4f8fbab33d650831451b733413e9f1c2545a7a236922e9b6af71e54802a72ebe48089b8aa5304c12d47643d28230182d6160a34b34bd6c4ac887a7a05dc0a7c096b102c9e3b148c89b7e706b342e8cafa82a7cf705461056d08058b4ad17b55ca3c825278c588619ec0fd3dc307a09ea9359c10cc60895e810cb095dacda2047478d15992a529d90513580fa75c2a2bc4a84aa644f3c2216e3d2040d415f28341880492e9261789b55ab3b4f1efa2
                      else
                        0xedf00a47194d2a42b3ea7565d9aad6f0c44ad14eb2ac4968755957333e58e98d9b89ba82d8c949aac66910b891692dbe60f6e5441485908b30dc23b755c7955135f6e4eb334830929633150f124a83e98dd5a198be0ccbe44933663a42e86e0f52065c5da9a60d90b4085076234f9656b811568d0a0a0c427a18869bd00b09f0c8f1a73c6b4580f0d00a885d39c5f8c22c361c82ecf64bc2107012a4e5a5d5d19662d261e15aa514b91a664a2d0c22064b6632243f9270e50542ec2438ac419a0f8aa984d974d6e8283e0d76fd45f313ae8a949453d44fbb53064a813741415aecebc552231171761c03131e003e25a59ac4683a9c6a8989704425572a087507ceccbf6c8a408a4a589cd140520968209a4ed4ba0eea4d9a2e3136c3ce927ad118bbacde1a0469652543a8bc1931029a43df5ea6f222d0e69aaea35d2a42965d9aab5ac0c3472e380e66e03465a72a4f0d83a7cf2884
              else
                if b < 5 then
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0x17d9cc3ad6204128ae9f7f80b9e3c6af483a78b578a3e287775eb0c6765e2e914aea9715874c6554b3b5ef1adf3cb4d1d6286c2594a6a3b3626e38ac88444a51de8f9ca44515ed4e0108650558515952126de0a837600c391460c5c8c42e6256eb5840240582b302d9b2122f6d5563b75703594f1c09c0c74b5204cc6b3a29a5dc4579b00b0b448c403aa395b6d624972d2923c2c8b07ae67902e962814ae4941417db2904a2145040d8db72087064966f253a991ca8eccc82ab24290007468e3f36fd43740b4776a1735031a13e66105afb979a0d5111c88991cdb04e9d3adc0c195c9b59fb7487d7b60c3684e187458358d81be74ae2a30c391abacd9a819ca113d725d9157a309521d582c4205ec4874702df2165bbb5566cae6c39217023995268499566c1d05f076819c522cbd788b81cb9440a467d80f83885293a286925f84159a5a0e1307ba488425e26cb44b02c877449ec9
                      else
                        0x7cbd12b21fa3b7053ba9a161392e80730bb2a4a22edae3ea6205265b22a5b7b285187d26bac2d7ecde088de98b83e69166e5798bf1c7876ab64e0273cea0195d101221ce815e9af44223da8f646e64c2ce27a256bd1a4b128db2b4b4284ba6ec0b20a1ba2a4e8c15591002f5c92335bf3c3957c4de8dc012aac82191808050d90b0f19840909b1e0644f438252f9d62b621d751dd1368b0aa1424eac07c08e2a2f0a4387a8a747937c1a938ed7bd6a1a0db8962cd8349cf8f53206322e2d2df3e4532e84adea44e2dab9787505e287c29c72917a172a6733bc196921d30f05440409137415233285e917f14d1024a0107a0bd9abb5519e04089e1d3212da70a369ac58260b3b601c30384ae53a60898c94668dfc0f9f5940b86a24c3060da008e2f4851ecb90147cd37614aab7052c43a7ea235c10f383a859b24870e407eeed25a5126a1183c08c5eae314a94ac9e6f2e0d9351562d
                    else
                      if c < 3 then
                        0x1d3350cf563a161e90ab9403ab34ed8ad640aa04ba16a8800da1ad171085ebef2c1d3c24b3daa5840276601557f70dab801c42a593e2350229ab49cd042a2a30aa5a2b02a6034ee3e3d55f22861c7282915957629cd4abf2671fa692b543896219995802e9a6cc131429d41046a80d697acc29439e936d254ceb30c55eb616b3f860885706dd9925012e1a27389a108a08a99c00dc34a626d8b2d534962b2e146e825b01d70e4c4462a11a9417bb00a88063360bbc7f744248364e0e064e25fa08629f4a3aa807036e8692adf2b14dc6419aa300b0f812875025b3418ed21b611d83e1e9688e41698922096602028dea7415adcd849458e3aee8b1a699644bb69f8c4a3e1d3757d056ab81ec79b694aa692c85e26bcfd6b0823c7a104a85bf04b3c44d86c15175ada7969098609ad019b7019051645bd8c50fc71411637544efd58edcce064be980b704527aee5517ab40e80266e05b
                      else
                        0x784daa9190553a5302c1d2889972616159491a8e9d49380a720289bec8809544e51d9aa90aebeb9b183765b19787e581607c9d932c864666fe4c72d22b483b20d078c8a1bca935243012191e54543547802d3184b15b6b690d49a2f202d5d097009d36590624ebaa4b16a100b5938380f05d77cfafcbb74ef50275e74f9d1e21854a5ba36630ea32a2d2b62c49adc55144123a493baae56597ac5d1cf284154472995563828134167d94c7d26d50529009e103ab9ab4b8b5f56b30431d625d8912aca84d4ea383049917785c608a142cd88c91ead977c311b60d62a8af25a7025d3dd3ab2a9269392bea32945b4b326c878f6cba76ccb43a3789187b0988c7e4923716cee950c717184e54bd4447b021815231726aca272e6129b4cb4fcd456e79a4c349d1341cda300fdb2f32655295e2e61a2ec26d103021ba8889ea3040455c2880958024048878947acb741a836608c2a3905b46
                  else
                    if c < 6 then
                      if c < 5 then
                        0x15d4d148882dab02588766f64540d258de0782d8e7694050974c4904d7970d2c64f96074182e0e72e1f5028c1f557935c22d814e82ce1c8be3562797147888ee6f518240b9c64456a9711972f1a65a0bb2c5faf7e728951411d3c3d5814f98e9e95b13db99036d9b0befe53dbe41cd024f50c45004d4d60368128cd421d5544cd384820bfb0804067e74b0a91821a91205e32ad4620893788451ac009f2ccceca48d9ea57c52cc0ac89f39ac964bc1409e2637708987d22485584ca500d6a227895ed172a812b66580d152ac6dd599760a50a0a926bb22b2010d84b40a9112e29227ce3aa1614a9601d05b15c0d5e0819612455850d5655d3ec440f3ac9e5b9f2e82b650d89b912055e948d3bf1205aad6ceadb63ea94181645f8e4d6d5ae7e11610a0a2b2cb642e99666a18a592d487944225ca2a2c9b44289b1441593a7c8592f8451fb39c949251e0e32f7328b141ca62a4bf80ba6
                      else
                        0x10db64528109427cb2174d501c55207b316b5c904d2434ab90ed1cb51a91db32d52b5491f0590b8c006ac8dc1c04d9dd2a08f9a336a92fb52938256b5a2e660dc9168fcf1f073e2b424ed1a52e3c5c58b4ea4c667112760405158ae932e92715cf1728538101d81b888dab99ca991b4079d265d49d47b298f828b3410646dc0da1e22044303e6aa270c44da48678a44e2d98b0d5c9e304e0d6a679e5db898f973c7c7df80f6d3b933679f643053d805a1d87d44a91a484c8b7ee6058b8bc58b70a0e417669a09ad09714a29a2db572db152d75ad244a0c9d44e1551643c61983214db9906a1f2ea1ed766a4fc259562348a9cc016c4d387447c59e02c18a6286422aae1632a372562dac0aa1818518ab88b634f7445b5e02f8524753d3b67689c1f7d15a9b944a41730d50a3170d05c412ed1226ee7a84062a5f2635fad0a9952c0201b4a6434ba6b15682f0b71117a0585288859e22
                    else
                      if c < 7 then
                        0x56cad9d4ab0c7cb63b49b6174b398003a5c9452e9a86800bd045d4b85db8cb8c49cc4f6069b1ce2da61b4ce13af4abd59e5a1aa5d35d4a5a41aaa20cca30646c58aaaad7074aeda9f45043245c82bad48910534202753409ce4b0ac9c174581b890e883bf3c70b8ea47451f8c2543cbcd94465d14560556465456e0d957ae930694e1f8424e4d8882f96867b116c1b0f62ac1945d0826feace4a381825c72a08967dc2704cc78d126a3501206f5d0a7a85cb802551a0c4f5dbb364392b5a52c3044f872b060d43a629246d4a6961882395047cb8e991ac09397485c1aac65a1e681b574ae227605603e821ef098b0eababd4e0ce1cd512300f9a872e360077561e0e4ad420b3a699cd78fc926633df4f62d2bb58b1a74a86f9c960f381461805cdc604a3c80779e37337115858a10b9b219d4242acf1b1751b8d2a9604c244dbc55b26a0c407ad0e94d4f85771aa5132b65412c44f8a
                      else
                        0x15e82098f5d3d06a17a6b928fbb2ad12a9045ab05ad75b442ea985b84527177aa578b2c2c43a34e560933087840811e9d934e0b22365a9d82a60450ea6f5b80b204738581c62c413c997262d3760ea4d9215b0d2096e587780ea4a0e9430b05579a708e32c7056a0c928ecb42ab8d595c5aad524d938b3c85f1e9d42dba1d6a9a8695930cb676e0c4d524352d250be70267ad209a3b052d02bc3abc3cc7cb82072b692828ac224d3959f2a664ec31310d8a1b015d5005224457c76430ae92b23a968636becdb19b6b9b27a27085f6d6c6dc13745cd2a1989a89342a823047011664b257a56d01a32231d0d456bd621889e3acd152ba3520b5d00ae074bd0490d50143ad4e638b008bc41c88f165cf4595982db9f6edc6d1717dcb450380345d557a669053906e384d493766d7b151c4baa25bccaafeab7941ae8a4a721d72d6588a3b5d8854af6e27395e4ce4c84f2e92154490a92184
                else
                  if c < 3 then
                    if c < 1 then
                      0x17afc9a9661dbc04da85bd56c019475b905a2c0a6644ed9850766a72abc01a93006dc1275439be8ac3919020d4b211599914abb289243605b49a3044ee654be924012c5ab3728365b2af715bf4a5c4b21c3d7510cec484a600b895e31017be79fd98b1e93f46949caa0d21b6348e5ba5e196b34515e0d3eca3808a8e0c35105484b6babb776129e09604c87b4f6c0b5b4eaa730fd7b24982543c0d438f4c4add64284715620d934a0cd3387005638a51540a7c064a04a9dd461d686ac64ee98f003a0192c31731bd580536c94d362560d309d1a103529d5578742cd412a823e4c66b5d946e5828076e8f92b69dd74f4b9f3c51b804c62439b5005530d61e2b345ebcf6e4c50b68a17276c58daea48033b9879d50517172045459b6412073ba659eada88601d02cd1ab4cde4291424cb778c6d8d3168c8e971ab4c50c42cb8a1e82492a5aca16d82d014b1f1e7aed3b86cfe74c9f28550
                    else
                      if c < 2 then
                        0x121c56b01a61f9818a50a23c8adc15c0bba8eee5f4020eb522de35121141277462e48aae9ebb64da88550b54dc876638c3651ec230f58b64086e2b285e8837c48c2f4900e8a6861bbb7a9a95f760a72c76a9ad58a628a6480cc897d39d91528d49e788159a82c838c54d54d4bd4c06098f633991712a0aadc0925a2e39c1366d58bf2d959ac9e01a166114a6b229954eea8b40d6565504a242c4150de0894561ea67aad879347de557d3d94b65ba2882ec1232160372578a3616b21b7376ad90a4e4ebe6a229da145581644e9556096b00c730d397aad173711260273e9c9857af093c4504d2ab26203f24d583c3e2ee4c19348550106053a6f4dde4965c95436ad9e69485237b4a1cc6ede3579ee6f0d22022944774d940461c8798b4d098249bd3b84c35d055db4c5c047b7a9569102819b0b6638cb6a2344510a09b1baae2dd7bf3820b286cbb9be1e80450749a63286b588a06abd
                      else
                        0x88a904edd33732e5f365a6c689b070d017124926a699eb30e6e242b2aa2350f180cbbcc4c4f720443c98840ac013dadd556daa60d5cd96900403797106db34a5cd135644af3611cb242a03b7405855e934301f796ea9674dc7841d06b98b293016a2a87495e8d9b3bd20db46efef4dc1357931f1e2b9b8d249b52284c29465b8a0e381da6952ad95e0e2ba065461a62045d69a1a1a81e41c2143192491eb50370a4ec813ef205e2d0dc068d1c5c21472ad0bd39bbdbf0d3a5a0210585c51d32469d945490a656756d1db3e48700707a93d12345b70d6de064068b184d79c22314ca524f387d26e9d7589116008b698d068c247cd0a65b58a24af04c034d282019581644a33aac4e55db69231f541cddc348c1ada74e73d0215c2ca7121b8481562282a652a2ad19115d709c87481edd9d2ea34756ae5baaf50835a1dd201030b97797e22e4662edcbca61964a524ca0ad90aa70eaccd
                  else
                    if c < 5 then
                      if c < 4 then
                        0xb4629bf4913a7af113a507df0120c69b40712044a2b85b87e92c3a9ef1fb11e6efd8b6aef91ac9010c2f79904849c3471aa292d7841e2c44de124a46cfb1ab4602a6302b158d0c8861af9292337553cbced6a4aca835691255b63a5488a533df08ae9602108948b8a4ec6110566f4a9179cba698144780b4dc16b325debcf65c25c711d72b75d84053ad084a824274a2c425aad03321b2a2c5173d51b4d421bbbd4ab4e16c53dd5750c328541fb37e525ae947981d581a094a649a903f5302d62260056230f1007712c080ee39b18914b73a59ca51c9d532b8f854da91c9df0a409c87305b5ea8a2c83b0229522f49f26008c1cc696cac2a2f1bd577186dd98f1a84b5827ae36598ce4cac6d86448a82870531d92c51a76caf02f633e85c9e0a2d0250a2d09c4293d56e2a320d3acb11f3ed9d00b512b4a8d4930c9ca4abb1155fb2a42ab678163d2d5dd42c1804272cee8322040b5f
                      else
                        0xb8f02262689e201ad1da87e605a49400c9092b1b323dbb4813d6d6b57a6263e4e4ab9871f9f80eeb88acdef2e0cd121b1069628743873d9c929955d5dbcc6a4a216525ac033ea93bc92c920d75193489b06052854a22937540b882e188e984163d92161068e96cbe7962c54176e44026f4f529328930303e7ac766300d8021c57a54c9076af820644b80ba54dd7329506f8c76cccd01f402158b7a49346497432851a4991428cc6e8e3da4a324c402741d0aa3e7ab8d16f52900404d4f15a5d440efd324a03495e7ee97ac2659d9a326844689789bc8e3040b29949347e8a86ced3a61639bb932ad489a6ad91b7d0f0059871fb360d2acd3c561dd5665c2f961ad273a0a5d4340efb220c6c0d145e55e82ad0c1434d54c296c0928cae9de3f18e4d2044c4d2e61a94a208d2620b8a949c7a2534cb15ab060a59500c695d51226803e00293b45810ab4796ba892e33e655d9c4b37da98
                    else
                      if c < 6 then
                        0x1353769d5d5ad582339e3d15c5d58b363281a0f2e348df5e741cfbf6292fa4cd9b236e701f6ca08342f0b00d436aaa722762114eb2fde0ae6e5e0c2a54229094057c609e07c566489c9844c8b0edd29ec4419703078378606d3181231b0a2cb8b2240ea3c011a4a2f1c5de10dc827aef8a432a4c2233ee98bcaea13a0b610ad9b1445ce8d625d6b582cab9cd838714e9920549c1990adae53ac3cddba142b380aa901390c60892d79832346acd20440e89413165d17398db26bc4bc533c290449d92e2936c4e623da3070028c2b8098065c72ad66f767346116c3662c88db76e8908194d7a79eed2e00c305afba44eb2168c548785099a134ae0104b640932dc3bd7edec4ebe2ed83c0309120cbafd506668bf98b62058ed9f811afab509836491ba3b00a256402a06769947e9a95f34f13292948ba41349eaa0821c308f6c8d444313aa961d7323e0643e48723813121dba62e00a8
                      else
                        0xbcf860428eb09758f1d8ecc7c492ccb4972e5b46ae3e249a9483ac0af6aa30e3701bb93133ebec94246132c1d875ef5e453e22824e93bf869040f3f085c78362a333d28b1bbd62117aec05dc66deb600a4ccc185827347a402464d75e3f50f48867244d1602f80dfaae97de7d1eab648287dd98f0cbb850afd75711cde329481b86957c3a228327a444194a280f129099142952e49572f4bc6394c903ac3a22e0271cb3515c34b08cd9238a39d1b58c17be9502580909a1d35acaba67b41dd7162109d2748893682262370f5d9b6d46c20b529710a045645c096397085235c98dde1464911bc36ddd3958761975774601b8c465430b8e80237224a306c22e6ee08968c94faeb40128f7662831045aadf76a435cac8602627587292258950983598f7d0ad04bf1efa282e8f9bbc551a8c131fc0000114f343194f042ee0b691e54222066cc884de5f4c7aa4314b2949a4fd1d6c05e7a2
          else
            if b < 9 then
              if b < 7 then
                if c < 3 then
                  if c < 1 then
                    0x10851296214d42d26bad154a496c0b9f818f763583569897ace5f9abb1d61c068d90230a8d4ba2d2a8988f15019afda95122e7a92abac023295f1f4c250bd04ace00070ceab70d84af42e991eacaaa953c7d133b67ab23040a62bbd486884865f8184963993c91abb614d72b1ae98573e7cb893106a5a8b4cda64915e57bc22a873d664912d759d3573d4bd38a5411a35a2d8327541dba9e32c2812711313463d3631c28a67658976142a0b734d476ae00a33e75bd79d822ba911970f7574cb55802fde87622aa675644906f90acb2b62cf12ca6a800a84aea535da1183a99f8ececa8460df24511a29d77569363d4ae811449105a6e4b0f8f7a75ba2c90c8ab70f5e68a678a7938837502595663644a9c1100519c1095c8d7624b9b0461fa56029c21124b4a488cd61326b99650633054cda27be24218989671f3f6803f2f05596833f0511441242157e000685df1a3694b14ba58146
                  else
                    if c < 2 then
                      0x354d8b53ea1c9ab90c4987d5a84129add515e3b19e48fdd7251d1e884301d629cf406922aca730953576f6dcf0ca932d6cb255c4c799bd268eb1b2b42e17453e029c06af8777818a313510212cb43ba617db94ad35d1c249d09d332420d78759ce1aa8125b12459f469254f260cbd952ccb253895b31770d808aead285755a781b51d65b4ac493398c4596236dcd2b24d03358a2bcc867855638aeb1f3564708236c081bac25a5065c094082a01f5d3c591bb78825ace0bb0ad2934d32511cf392cdd67349fb13cd6c4da68a14f4d4c80964b46df0d2d2d3b6293cc7e8c71a4b785bf0f1cc109530034a312600a9364875c484bd4f34d9d4979a4a656df403e047202f0a8d681741452ee8ecf84b66b59876a35601db52ab180c188206129a11051552a40892724dc34a0e00ba7c0a75c083db1d1201713583c0a2fd95211425d8b6e93ac6c92f89172d4002a361baaa1e09a5879804
                    else
                      0xc6e481b088993672fac72710118959a324f693537432d4a7c6e3a896c1c90b212ca7627cfb81e7d64ea04ceb2431efdb395eb347ac9691473d580bf24007282828687318cc59653924c35d0d90f92bc888078238a99127d2a42c9ca12170f19da44eb1bcb82585267c0094f8f72f331ab55b860f95b6408651c3a76a46ae2651310565098a9079d1841c187d4edbb7eb87479b7ac1c4c0eaba3f489a8407a2da627189f2b1c4865e003b7201070a6449843a73e93e5e363cc3f7eadc0430da501657877125802334083f48c2fa70755c9292dda90902db29ba804c0237d4a88899a0e405cd3c9cf0adb9d7c0cb2d756dd585eecf585abd8092d2a9954e31dab2c82f3d5880e070c5005e4a6c608a1082221addf3a2501386260a360811503672c022e5e4169ae2d528eb975b10a05139475b040968f34c10df8fb14200b73188d6424d0cd541962a709d9c2bf18a9e7c6e0480e9ae02
                else
                  if c < 4 then
                    0x11eda28e3808416aed50b0da7cb3f5ef3c48b56d3564905990d5f21a5108ab4d5a0053b0634b30cec1e98bed485b46e8c6022732923030602edfcfba8e20d6b0028802e0d039abd0373a09fa4609a3ba86aaadb0e4575732fde17ab4c88e5cd9f8512f27c3bcf56bc603edde907eb56233cb8e8c1df8310f535c8709342495a9ca7aed3d290dc144253e68e109d8a5a2ce3522152b4013350c91252187a2e500390d842c0aee30873140bcb8b25a432b62cc4f18a485224a3d90dccbd289d636b300d52427aba814e69dd34689c28e86747a6c48c100ed7be02d6e29a5754bd9d413cc16d53893b142d41ee65974c8e3c81202c12a8f58c46b644c49878f53a9329408361552853b02750fe2b71ea59bd84a2a8920a80098b6ecaa108d83a5e2dd8ba0e4e018321b850e0d5b78f4dab29ee821010fda4d7b45122024c112628145117361102068a1216ba93796a6090034871a912565a
                  else
                    if c < 5 then
                      0x124b609e84f1336a02239a22d0a54382aa665ce938caae850ab0bac6c9c91d80661997ab2bd9843e51c8c0998648e56c8bcdc5cc0504d3ab816b46086dfa2607c645a02212c62a1e8b12aaad118f95ce4236759549d35e0100cb6a84455b1439123875598959260dd22f9297401ad505a55747181d54d213c31404fa84a5782b207e5473f7829c1e429b00dad1cb8326c52d7408e03b7abefb21ae265a2a7c5b982a90183651d811cf6aa732bd29fa81ca8e8e7995666fce8a2c5a61e8a2901d92962bb9e1eb93494a23832680a4bb2ac185a815096a56a5530042b89895cb7b8798bf7c792181f6a6609c3c05cc0ed85d276188054a611f569039ba4298d3a09a9d9b97e0ba9f76c106ebe5b87f6f01d7a96c52022af9b34c2cd7642db94bb0675b0649b969a824ba2b2d48da4f55a86ee811d2f64e9f922154b9b20f2a14a0503a56ca1e9e229a6710d789208d68f8e5d3c236c1856
                    else
                      0xd01b552cd61ba14aa25401e5106cc2ebf4d58fa2816232a08b5710ab080359740340a31031d816405285319446e3a322b6c6b4d57208a42a60a9f8e5d2afbca62892a1c1bda69ce23be25e8088d515d3d19b9f43819c33f65db69a6d75324d2ea243769d23540d0daf595d870a8ca744425c32c5c42a3ab6e326b7df594819033191e2151a01023497448466f172c2d4455720407cd3e649214e9635142ed39f455dc0826d9ad612f253c92defcd449963a63364c592815a850b4d306235b26b84df2a316161070eeb5b789d3af84ccd939354fd6b8d5e8b46c9f8f98428906c4884c972e5c79954ea98419a37a225503a6400992ec5b959510e1e114ef5b705ad15af3f0366cf812fc1145236e0088c72e45969321d421cd2110b2ad18482f8c1f747a6b37d74309305439f3aca5aa1d2ce0b8c9118d2356c3cb88e95308e5945aa69417213ca9c0e80f149aa0f360b1e2098686a87
              else
                if b < 8 then
                  if c < 2 then
                    if c < 1 then
                      0x135892416928672610889adc1dd7ab42cd16ad0de197213787814cd5ad814d7638b0b3eb1c900521a168a787137a127022f181bf3d19f29ab0424e5ade6a0585c28d187db0cbd22bab42e5e86a07615372584217620c5d8ea6faba8be8adac36a0fb03610722dcb0eb30a8ca5e51915188cdb8253a9d8612c5b166cea3e189d2cc65588c36cdaaa1217e2410ee6b0e28d0a23b50521a952ef0f3f7438db508b831c2d44e368a9038e35d337ebc0867e69931bcd6322b7587db933ab8d5cf6314b46cf084ed19054f60fc00e5ea5d722c8c9be5a81f1e48c1b380473ea44a831664aca70651fc9705ad001d008a379527040e22603962ee447d210812205726b11d445aa9441e8492cb5af502bd311c0b510c1fc36a4d91040957160d06b9c2574c52007aea2329c4b33d7ee194401223582d6216b6ab06becdd2a8752e24206dbb50d0033535113dd9a9c2a7c17e58f352d11e48659a4
                    else
                      0xa098f030a11d04963af60ff04fbe766d586a0a5f944c2900d7629db2d58ab06b940a662cec732c194d0ea9f991734e5d1086b90bb3521a542ac507adc4b79a2250d943c9c444fce8c1a4600a92f03b34a287576eb4caa648490d094ebae3a8c09f08a0d9326d091a73814985a008b4792439e8e05ccc486a0cb60c954438b92a014552d3770e4898c04c50af31bd67e7b005b4329a17ad07541b504df80c4ccb3290a9688fc895b62cf05509e9459d0d247488db958ce0e3b09786936ab6b57727c49102c5aa56922f877e59c56a761fce0e260a0721e7549e544a3a12401616c0282c130d4daa92aa50f41b5c680684866a13193e88c9b65801550caa1c5a0b9b43beea7bfaf357403878dbd54f482558fa4b788e4653527c14f57369cab742912b2bee128c1e51124ecad2097eabb9682fc8524014ac00c94d480981436de33fb6fdc47b215ec68b54cb0a2e12500d31ccc26d8e17
                  else
                    if c < 3 then
                      0x1058d5253d0807d0293d036cf5b29420ce4c869865e76622b9019e07b60dd2281e8ba43668a12295c1c1ea5c83a265fd2acc464a0325a2c675003c397e73d76a1a0eb247049a05c9ba2ed48a8c0624a19e0193f641924878ed0ce628ab95152303a08056dd46b59cf7574880009da1bad415afb8f6506343244e0898cc94c92435a0c26ad26d9d487e72dd076785068128f805a244c266613078ace01b381a159756999101713c2741ebacbd05e9496d5a4e3c650c80af4f182c769b03c60b4740651a95b2c888094899130fc4cea7509251c424b921229cf7450250675958c66244ab67480cba4a15dd7efc735555a1d83225cddaa665a33832d8f2969a167170eba61040b17ea1e8656ec33d85085ab444c3b3b4a2cb34e60738c136a18ac908c70f0a58a4a9cec9a51920a308658bbebe0dc3d36d41a47924c3b097126240918b46ae8308994a6a4debab8492f528855899a43000f
                    else
                      if c < 4 then
                        0xfac31607058f660c601452a18679210b672ec23b5949a5a4931d941f0008050592825ca86cf90e2e88341a6cb5f42627b3643bca92c09e5152d94494e45b896a04166b2145412de070f2e7a27e8d8576c1190652c1ea592fef40c08de938f82259603caba87669495c76b3e933414c67548aa352861cbad6fa7a22a0ac902e6a561569c29c626015b12fa96d1d6ac2cad83e96c4bcc2cd88dead0ac2d16288093a3d92f7f82ba85f75151512c5ae803de93602a223516e6c44088f8e1a36bb1bc2548eac0c5aea94873151814d33d31d5a32c1f5904eac81420070152ddd84436eed41eca0ab20c219e5e18fc39e8620da148d1a436d1194d258a88cfe4d78d06082a51935c2d251da5ab67bc4f4e6959b0221f40e0edf860e6c722103531b113c0b218dc350eee6050a285084787df1aba23b1689f4db77a0dd34c54435a39bd1b97d3121c1c190a244e997d0add408790c804b000d
                      else
                        0x509c3a08aa0380c684f890d2c03159412b46c2528e2a0bcacd8cbd7a7ee8e30e2238071302db379cc87176e870ebea3f650c31c0ea1912a52929dab746b16ac43ce2c9305c08a48a242ed8d59cf25c500ca1d064beb5fa30ccc180e009b5581aa298c4a5e10907881efa00c2f2653e6a5c532b77d0c78e040a450b54309a4d73c48a63a65e45cad5f74d03c061fbe1f2db359e3245eae7d298bef66cd6f10c9e78b84a2652e4ac7b31eb64961727b82c71551724ad1a6db576cb471d216594764c96d74280e0151050d6a4195042f11d9b225814858f8d9c6028f4e0b1651e22e5dc91e411d47a0a7cf797c5506e18d99505909d9540d356516e48116ad50aeb1fbb485e1850b119c26d1e81268e142c60c843c9d2d88598bd3423ed1d13732d6102410291a7503468b4c1a933767ccbf06a396354c47842aba79f4ccb55c246ab90f9fcc454cb9539295067977060614ca3346b9940
                else
                  if c < 2 then
                    if c < 1 then
                      0x1110c226c1f021356991acc62865b341d62b195155c012dea852233b356b2710e2280434a517837eed1b92083a5478055892e81e2a5dd4b98727561e84aca4e7852a28f41079e9648744fda3d4860f9e865d3a8b775b068d68ad8754cc53a4f4152823c75a14d5c952939ca2ae369b170846d1a315086b860096505d394090112b3182b985626a4a8b823cf79222931425cc8415095ca8c41c858d5a2e126c94350be7524ceaa1ca07dcc68e34bce0d0c75a8c7eda56efa8105d5d0b25f09c511d7099eb49c3d23129d40525dd4f1e380bd6320f80914cab9b160d1c29405af4b5a7179034e309b0953a42716a374d8042108a12b4285baa1d727b82afc75bbef6ba6200c417386ed8b7e9e04e3715f948818a1a4094881bf48a3f4d6410f855161d10bd5c3b9254c3be98ecc941ccd27f1141564a5e537336814be3601258f6e1262d650f8e56130ab467114438bb98c7d82f5a8c4cb
                    else
                      0x142f954aeed0373213be78fd89b22f56833172bcd775ce58333de156b4948130ad99e82f920928ad819aac5f9d925ecd108a2996637899f48fea8b017e33e8668a166b347dd3add6038e4a0b735102dd6305d87528cb0d103cad75f453019146c38511c33208958bf6b5145371118482849d4b34fcc915cf1525ac6c7a624ac0a100488bf1d52dd73666c317a0ca2b353271b0580fd3385270f5881d013969b03aca6e930336bdd4a9889660d4ac9024199b003da9b4a9183e1a66f1f704a9be689281303213a872f5416be15489ac1519110a85589c18a9472701084a10741027c9090a588a2770854a14ddbbc7632ab38f6e5aa78f859ebc91c043a48e02bac19c82e2df2e8d6aa6002aaa03610c2c62374ca86352a97a7040852254142a9443b6652d7cc9cb522c912a5a61845c2314a6aa16ac2fcabec80b5b8c6415449cb357c1cd8ea739d5293189041964b81024e312a21f05e
                  else
                    if c < 3 then
                      0x15cecb061ae86b4d1e2e8d0dd522b668049c1970e3efe70f2f11647308e4062a797978f1221d0ab958ca2d69d55925e29700f05c92b52a0048a0143cc971284d8e3a2f04f3fba395c298940d4612e73a9ce859e9424c318018b531edd0a64b11b4d2268f9c746e09f8e2c1b0c0e23da4cc1a9056d62d94c74db258d16b89f1c337b865088ac09187894652353302b40056108336c0ae6319303081e38096ca2a07eaf00b6b08f1c3e94b9dad828b6970eaddae32ebe24dc6927176f306ed125c5061b5e5c9dea57305d8e492dca46af9c082d71bcc532082d86de79d36d1b2e3f3df9b5471044536df97445881012e53351488d597572d264238426443d01608c60a16e22a80021d12b86b8c1420412440d1680b8e547a1c08a6454ad2c5830b9689664dd4aaac8a273366d08a884c471acda043e0dd987d253609d6c0c142cd0025301987087a0893220e901726a4e7f6ca102b80e42
                    else
                      0xc4223c175890525a3251ad8594b679bbc4e68155aeb52a52c8e05079001a1a52421a6ee48a35d70921083d03f5a494db986c2083ce8d846e7eb95304c3d24c89fd32f6cba84a59440783223c3ccc2c992da80849094120719bce5e19c5b1272dda2331f98bd11e2093790816c16f162afafc30616441804aebb4c51c39b47d92f2a0e2281c25a06b8dc612b55469f347dc131819c4b44765176cb4e91997605ba6daf0f0610bd90ef93549c69326a28eb0d1ee6821b679e42bb2163a00bca5f3eea53d42b03c29e9842c0c203b740ed31c3cd8db5aca29d502923356a72b52971ae883872652267d1d2a520c89106d12e67269d704c9499542678b707aadc2e40d970148f1d0a6684d7afe0aa4cdd926376043a1ca2ed178f9b02850e28ba7012093d697833b557a51a060968d7690b0efef162d00c14103082a7474a458d3c8af05664875eee6abb04c795bc1d5dea6aaab9000c99b
            else
              if b < 10 then
                if c < 1 then
                  0x124e2f633e9385928c3e2ea8ac83115bbcb910310946ab39a034a9150b419322d4388451dfa698ce6d88e747db2e551c02729e2d22eae9c08b6a429d104c3b492fb0637aaa66021db7408c44835792246f2dbb8b0968300b2272a4d584a84035dad016050060a905637811955e6c05a4819c1a7d15f372ee2fc95b797b8af3efcc9530b35ac69aad342e4e0b2ae2306ef152970f139840662375b000a707203b920c0cdf0c50906a4a48170a11d88096eb42aea698e3631c35a5810001a56e2e4e708395b5540f6c81591a8419a18662131437accc0ce58c22b6dc356164a5884ee61e12d9fba60547237b4cda1624e0b1a0d1a437149d3c76fa0402d5e98520d9b419759f107e968d81ce291f7e241d55f662a0205e7340a120d02a5a0cf4d049a7a33683b202ab4a4734587b8568a76b7585f101852ab76aaa284bc13f1caec4e7d3a68f28207030d3ce3e2f6075e641e5c5ab72fde
                else
                  if c < 2 then
                    0x4163f7f0e5549afdfd2b05ee138d62c339f5a9962564d0f9a3143e1d55916996e01d100e6ad7c3dd0732b052ba2d504dc1212d4b70011d1e385b9a318bd929263e0662d35d877031f8e2c6c1536009f1b32001722e7a4505c23e2a9600e088408c8e507489ad0c0d3e99906a0f88d894493250a5572b327152c3f1cadd5c9c2aa792a807762a63252094150b48f9206a8139ad0808f457608d78801a7448e214129c3832024e0c727db29806a5231b54db86951759bf4e0514a940b2bc4d58f79602200ed59c36d56b419a681bd0e71a421669eae5d7a0546d44bbf2448b8e9201cda9a68a194cbda345f44e2316cc58d4f196b3a851633b96d64eaa60b23841abd66a75e3163825c32eb592462c6e3a72d631f26869907d7a3ac30b8f48862c106850ddd67f76f381e2661530ba1a23ccce495d5c1335b30814c0b8e31120d5df0565036909d89e32f9b202c4c8d47ce67a172291d5
                  else
                    0x314d5b6ca43f9e40f0f3a69cd2769c28990baf0ca6705c444456c4bc85ba98cc8f60ba60a970446bbf2f059029e6543f013c001265d1ad843a8d901599897c1631388aaf1e3b4c4151f695898820dd9692241f34f1b2dc11974fa146d01ab81c1faf4cec22c9b05b006dd2b1a81e3b791263b09395045499d9d45309b4380002a0899539447d03e32c87cb440e489888df84b2718ac03042a55afc5067ab08bf0f1049c12b200e4164b170402b30661e1b22f1a82f575938a766aec4a0515c70b5031d3842652a8b9852be49e0768826d4ad7c42d46221b50345da964a4e5e7f2939e3f3023c6c6148d162ac258c091953e123c79f26e4f1722f8eaaadf857d4eb162654e188a5ec9f8f351b77715e4e2ce1c3571524a3762ed9535505980a304b122a8138715544933151882f647891c069ceb64d5d062cdf0b8ee6fa700f0f84421640f8b2578e3d553942b60f5664ae457a6f5d38
              else
                if b < 11 then
                  if c < 1 then
                    0x2668978e9dde3acdd857b686282a65883707d104097ed96bc057d07b75e5c903aaa70532d0b27762d1bac56ce397684f1a995d15c9a832c14d1ac5778e8a92341bf1ceabdb2946f09292c5d9a06c60f624c836026dd3e24c30513e42cb7643d32c79691834d1614a37809481445d850ad1d4b8e2450e0a2ebc2a20d3095e96e0fad300924c897a54499f580914249bd0d53c346c9b0ad6ef522452c4794b0235af3c14f3a7502fbb51117948eaa85a265dcad702b856fa959654e7ce2cc0ba08b02f33a53460567708871a28c8c447d6863844fd4ac0272320964b342c68ba990402758de9a31b522249269f8732ddc2bb770710531d8d538fe9b1bc21a0b96b22583144cc07b6dc215400042371ad07142e59c0749108b808635838284b99388b000605d22cfe6b95021256124ef2900fc2301229a1290a6abd633abb014ca83f1af89a908cdebc957d4cd460ae942404ea98a1295c
                  else
                    0x105cabb64acb9d20b5cba94420b10225bbc4e1ba6a82813a2ddaaf7a4c7353431c305d511cc7f0a9a76d492cf5c1133789359921d32141b4f098e9a3e39d6f3a827ae466b41eca421ad1adaa893eb19090500c7816a902c5a112861c42b035efbaa6f058f3205f2aa3690ba991928d58ad48baf312bc926ab3fa705596635ea1b076831b4739ccd48a689b52110ac3a740d08e269d2b3529d3542cb0f0f44c8a9a0c7216d765161a6042541488de5b65a1ea4ec6beb04c746754495786f9246825919f7cc26de9eac4d6281c94f74fa3b976f9d306eb64dc0866cbe275df00a87e38082a221c70502a95cd5f4d74901ce042ceb12f6573636ba03304a09c3726868d7b488c78329fcb34fcd562c5121e5edcc408802c4eba85496796463c05663aaa80d23aaaa5e1d4c6c9270d4a9b535595c522096ac7ab429696cd0324ee0d9886555301172c3542b66adae7d79055727807cce7a2
                else
                  0x20f44af1ccda5a8184f82ad29f7c7864ebac43497a2c72fa43e6b94f355bc19346892652ad006794bdb004b317c42560022035d9a0e2862c1c05e6688bccbf043d5b92e1b2107854fb54dfac362513baf41bc31a98a883f0131f90c0a5a46b4a2f02cda2447492b46608454b802fde14ee38a1529e462249c381f4cac77a11652102811db05a7011340583592915b8afdd4d7c1068ba7207329cde7c99a166b17c38d53292ec4c90b2927713d843087cf9f573aa18175c8ae5a35a975051783ad18b588926adf3662ea817629ae2ac47824231d066861dbc24670468b66a111b3dfc688790806a7c4958880857c0fe30b0c988a118fe6c41402b582b46e4f412e524652ee0669256dfb40e155668674313444b1667153d4a711161a5df00432449c5548559689ce9658fa323ab4268c12f6e355149d5d76e65925f717dc0500818c15d00144f81b9b856b5d3c0121bbd5682d38a9113
    else
      if a < 17 then
        if a < 16 then
          if b < 5 then
            if b < 2 then
              if b < 1 then
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0xc289278405882180d9e6b20c05a256101288003900d9224c0dee8e4956234192edc0134129b1f5258906d452a7d5528d7cd2108c1394d528881442d40fbb14b820490f279aa732e2d34cdf0d489591c711055e8b5a58ca2b41cfa4f918b92260488109c435e1ddb5be61caeb236ad46d60f3a8b019b2503505d473d22baa599505b2475f3f3ac3f1cada234eb565429012b40b58a40ac5eab1a0d2285857568892346895e1569c832d3280b10eb465262d08681abb931eb957c511040426bdb60328a8b352d36b4d191caaade13b87175553618a996f23b894c9c5ba274b9e44f1b3dbebc72270b970c92f24268ef23287516bb84518f91404c3c3c128a23c0b89006a7d4d18e70f5b3e45689b61c0de626e0b060f23b41c21db53769e937d0a011bb4053810c2643802cfc444a544a8612110413dfa17074dd6993d68d32dc2d000822c3989670d5ea5fb6350c78995116166ea4da0
                    else
                      0xf269faa35c0a085069404ae44d4c0d4441c1a11c421a7060af6d3a5a19202a561ba2007e61db6ae4556c544275b12c9a208c54dbc5970b1a99442b159c321c624936c8215b353968d245e29e5f2cfd05e24f1f42d21a0b2d12b63cb554f6454ca3ace4e1414387b6404942e1ac49aba526dc368d589b342229c91266baa6ee13254feabf62f491722cd0897f62402604d2496c593013d05c4b4e56e87236965d0d7eac57e8cca776842c58b0ef2980f54284b69c2867317180eed41788c15497c251a000d11c5223e4cd7f7e9df5eeadd424de52e747599db91db5d2ec24603a381d672a1b10228d8b15e80822510d6b4ba396532d00fbbb610c56813e2a47cd55586e096b37b45bb95a567b196b86b1be8ad111a6c6d2452092644c0200ab79747864610697120177eacf9d6e829a0751cd4c0d68003297efb5baa04b084e07056d25455923a4c4862404798ba53ba72acc2790045d
                  else
                    if c < 3 then
                      0x102002731432b88a00cb08c84c7468dcde78f6e21485e4b5ac0242a48e2ab5948ae9249100210ad8c14261e7de5a003013d2e3349c4d03994fdd981d083859cc5a1fa77d22e7ea4a04461d28012e6a8e97711d9a8f0a82b0a9305bd3cca268cdb3ca348f4a446c6272a8d75a5e9cd311add413083ea92215cfc208fc3263e8e21c46306ae0e80e064819946a659002a93dd51008914f5afd7b7666a789a695d148c6cadf2d48a1178f000920ea5846420caf60e0d9442917935121c959a910c0852694966b0c452e9114845199108c003d59c6adcc1026cd09291d3b688c2bdbe348370456d36bb790adc06a11f442a711b23a858865805b7e906b690de64d0f7571f51642140c726910d05140691aa160f2c39689661d80e7d2c11771bd79838e084aaab19bf3ce0014d691da43cc11a70e8067a74c323772809a44d3ac9b5a1a06418d0112be5839ad700f05418049e3c6c51a9944b
                    else
                      if c < 4 then
                        0xc9ddeb6e55a500f8928b669737b65c092a357047307ae1c314a29b8f5d3b420d0fde680e4044ebe4bf285e94834e16a5bf6daac3424ca8632cda75519899beae70e2761abd6695947726505d6b291c26d114928d5644b58c99c54e621389d469bf4b60548a7217330c8ebd9a06d1800a683a1a8fa45a4cf6b9a78d120f02aaf2d7b3cd0d921a740ac281a3585148e9ac58b391763085c6a4367cf21b82ccc99848d51c01ce9a25aa187aca14dda85049a85234a0a3190080fbcf27b2ba4228ab21d933783e13d04fe9d9894182d64e142c6e5caa0321db434b68828227da06a35c65591323d79b4c48e91387a11428fb223148305ea633484748512e0ae3050a501138a5dc35e05cc05c4819f20c07984ef13b554c8e5043350376700f4b773209c3c6ef2e254109e5b4ede05a64db7585c93470f65413a16be0b5301b368c04842c44c0d3555d838000282af3284847752a70acc549
                      else
                        0x136946b842b9c5e9433a4b1de0034d6ea1ae955c19c4a60695349334156ed16e0a3914b6229e6b51f1f04b46ac742e6431a7d95267286286d4ad8a84de69d93283163d706241e426589a3d1a83e6e1d05635c173816d295e7acba6d6a45d2454e494672eaf49092cdaa2241c5e387d6ba540d050b188d368d28748b674822b66c9b22ada36a94fc70718edf1c5db93581d3dba6c60de076d892246ce4040551535b699829842e5508395164e55b4434da3a36665251677534c26d4a067706600a44c350621294242d9a505b2292d2f0c7acbc3472a2ea9e59042ddb9780044e408e2955266c03b43898e015e7607060e3974bd28c763560cb61694506851053804da0434dc389b46a8e423e7127064fa85d00413020ecc5866de30445abce34d104d2c411c838d614cb350d8a9ec69ad910873f8a92bd778c9a497a9c1b1862950d437269d84447905108c982af9b0c521eec12d513d8
                else
                  if c < 8 then
                    if c < 6 then
                      0x688888461d4a2404a804ab1a9ac06960a6c9050b3f698c058b978d46941288cf2147186eb60973a28a597568fbec1111b72d9278371780a882ede4cba3cf5aeaeb821689171c55610aa12d4c888823cb2c5858996d7a865719e0a2d28152745b184e6045f37492b89664884bf80bcb109821b31324c1a835d5e08f4716436a09a25411b4b3213d5a9306356b254266aad9457560db6129c8b7b36a50a2ec10bf6cee68f9ae992c1052712bb229007548326022ab5b1e006912f0af5226c982b6470896027ee979b51ca986ecb1c4ca1b3c1a25aa3314d3ab5130f8facd6ae06922523baf44e0bafe9df47520c1107955ea425945a3269d172e0d3d2f3d5538f2622f293ed151369e84b37c2257514440841da277142d22380dd24456c8352975d1e231a4c0174d9c7ae324943cf808bba315b59b0aeaaaab09a624f509490003562cc8cd02c61f5bb2fc79f542080b36e8db00acd3aa
                    else
                      if c < 7 then
                        0xa63c8364d54025722d3a4d13a11d50e3007709aa5360317bc12c4d8949fb95014137a95615ab0e0687bd79330b27ec8214b19cdaebcf2c158003a5b1dcdf589248c8a353183ec24ca188ca23a3515b1148d4d68e326b029160184e2e7986941c9290ba3924114d8b9ab45d3668693b376a7af04e18508c68728388951f086ac075a45e0abb76085a5042227029fa6b0aaf292969d5e551d883271dd143a0a9af072e24f34d0dca2f1a5c8a31d3b36e74414573460ea32421a1ccd204a604f856d008bda234eac9306411b254f957f1f02f0298b4c4b812ca28f5fca236ec3272e17aabe350811afa08b030c5354f72909a8e439f1ef604812ddd808b44c5b66e93ab6eedd2934c6c5459696370cd01949a36aca6a268d1be69b1d0f1c8c41c54cb29e060b07f45e5cac553df6c49d180226f1728a93d22ab902d8a5488821003da00360973ce61a56f32600754dc21865a68b425e7cb
                      else
                        0xc4fa90f3d0176e2cdc53f02744beb959e3cbacb18ae07b4bf444890a30c892b7cfa4424ad8b7a0c939444649fa08591db688886b40cf57b646d5e16cd5df14ded2534f6b0c6f64b1e503e2a4801a0de8a11fc39824ec5bc2864b189eab184fa3ca2c569d7290da1e1cfaaceae4ca3a7cb8b819c62c47bceb0089cc6610881ac8118395130d0d15db01514e76541d8a1399d0916e0964d648b73046e2ab708d923ca6626a8a91408369f1188d5dcf3c04b8c1e540537e7d4da53405c060ec6d535356ccb2112d93572e98134af1bbef10d88e064ccbe7e401aec575da10c013900dd8126906d7904c0ad4535c126ccc39b82a1d8710ce8870256d2f9c641546c1af8e2b6a1bc995c3be690ab1938e2a3649660d700d06c70271713b4801c64425d5156c17559c751a37141e123560186310841da646d531d3064db3386bf12803b2414241c3aee785c13dd8d190a98b58c2930217d03e
                  else
                    if c < 9 then
                      0x54f3d8512f1374c6a25bafae96661d5989ac4cbc858282752a4e8db281aa166c8acd7232ad2413efd9854549c601ca88246adbf0c6898b28d59513c6e148baba02d65620d81374e53675142955200077c30cb704f8017627cb440e4ce3aa2b08961c7e11330298186039b41222482a4cea5bbb5606dd60b2742a1540d00f60ab0392a01a66d02bd343a9208aaaad2632c12654b471862f4f4006b22c14d48a81b580745007ad155c14aa80564245ba5c3410d5cd86151cdd986ed7de5d797ab125d91194e6b0b4a22d808e8472801148bebb3eb1b9e22e0482cd0a1912a3aa66115a24ef21dc7d39981504a42e828918870359a560343a712e5c4ca6a4b529e1a926049c9493519a1b2e1c21a863173946c8d906a7cadf56090978d7f00650ee42f42e29a4ba2c05fa2a9abf7954e5f0aba0272d755a3591d4400d128c26774a92102cd3884d1138bf16b586c6a7832edd3535ce68bd
                    else
                      if c < 10 then
                        0x121db6aee5f991172e87a08266019066473076ad99911fa4b2be531ae50a498301e82aea272e728cc8e4e622854d3d6341f65ed76f762213e8c7403b45ac5012842932de49a7af861e4b181299c78504670cdc5ad24339bc9c0db1b1524a8c299da73398d45e6253d74c124a0f19416175679a1806f2a5e21708a246b1b3aca59e07022a6ab787dd9aea718a86a25b244cb09667543734561bc26407135035ea0966a7ab8a95b870cd2e40a6a165a9f612c8a8cdf585081008a42290a4505c2d6565c88591e9287614ade2115b39500014178ede84aeb902f52c1633569ea9d352eba2a7512a42c1059298e168858a0f2e151d0192cd60b2ae28f196e48c396a291a662992d767210c4aa7a62c221a0ad4744c139244093aa843c8701c83c4e34cd92b26522a0b5d2ab8b43cb50942b5566621ba2d4e3e44686356a483af44fec28a42d81bbae90da857dc11614cda70101c0c4acd009
                      else
                        0x1451b025195dd04e2b00129185325404248cb4b1a96709cd997c74460d07b949414327a78ab8c030ad08049e327509655495e9a972dd2c906bad130b5c3e01418abc2a05e8116f61ae18548cf5b649d64c2e49db37ce4d780638b4b6023a26e1d41b52819eb40a70ebcd2c37955614034567163ec1f470652a275c8682b564caaf7d0610730dde4e0a1d25f66e649c4f78a023e6ed2521207c35d1c918bcc2f20be5aeae67653413a7ed465e756c984163b796212c8b644c3e2928ea2c0d1c812040da20e79cd662b473e96d831e33756aa066e5151340cd91c20c0a7ae4982a0218d3bf79c3360c0e27bb7135f2b3139f7339b3068b6f1534e83b4304054b2e2ec159adcc8b0ed6483b92d33fa6e553718e0b4c92195b2043a4b760498d552320db9759c518b245ba42261202e5b0339c443c84305d2b68665a26740ec2af00da42c76658a759dacaec5f24a33a55e32524cb82469bf
              else
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0xc52b01cfa8c72495fb6ace9245b8268ab56e239837012bebcaa3a40ef40475b3624a583a8d71714e2ea368c377100f8c5c2263e277c03b8e142b33e1d84c1364648217db442012cbf1e9c8bcae96b055c508308a958b622b81375cad93320657bc0448eb3537191190e6db4c02c7100c02a2a7ad5ea74c811b3bc3c35fa56c4be32586292381ed368821b4028422d3335b292400ba19b09ccd825e98d017538a1756c4cb131e0a20ea920bf254a4ace288998a40834a9c9d792ae0d67f39823787239172456173a89d2aa74838ca4b6003336411b9d295c41494adf823a2381a8123d7416633b5466473b6270c071ccae931af09bf1442d54e96122f294b31a147a58b05c1d91386a29eda7ae140184f4a48d3531163a63b5cb0a575de52c11c15c730e8b96209f89a2c21be6ea9b602cd2e1bba496a2ac491207b41a1e0c0815b3ed959740f0dd616863df56a99a4a2644306e5ef2a
                    else
                      0x2515f84c894f849255b425cdde52e649c0f6dd542604cc473788b36920fde7f34b32666c79540fc3de654679c36a822c3688a3476a0ca08f18f43b65a10a8274f19855a3bf5379d181c19bb5b87cf3c2c2cfd99752ed36ce924f3562bd02238f9f21026b54ec0d55526d6839684e2e3eb23d19eece5b7a6070928b2d82b0c0482227c609085d2d69565bcc8ae15a5555e9dc249a9359d80658a406815b8ee685aa96032341648c2cb0e3e4d5a8076a76318732e93686e5e99491012797707d2065a03c343d7004e902291e800981d00530400a05f89708374eb9d344aee2b575799ae4e24d3b322910c5b615a6592479b4a2584d316639e628cf1e9319f2a852c941853b030976452c44e40a488349bc201d5b90e42c846b49abb590433a7a6a12b5042721a258d29b8f105bb14e2a0a9525a17c96bad6c1568b0a10022a50e401b93e64cacaa84f9806a0900b638526318822616c3e
                  else
                    if c < 3 then
                      0xc13890141ba3a5206d8309d2a778f438070c014567441a54278fce23162252545401c09e83a96422c8c000f38688e4835336019803ef154ce038c8f207c37e7ed0e4cb820168d465a3b08a1766ba5af310301c44e4f9b561cfa845208887a294be510e0323a4cc248e48ca2a521b17246c39f095adcc7ef5242906e8e00920d8ab05981b5090f08020701eb2d9d4cb922d81965efc09ebdbc56879599513e6240339cad430ae03a76204e1489a328d72fb5b604792926595c6ae2fd406164d467318d90e96acb69261ad6d693c67a59d17b2c6336586e8d00632b379298b5744cc4255a355364250bc7a2464d13938f88496881050361526028ca26ee42d02825e0d02e97a82f26844564c509a6f922b7622d5e0d3554b0c6ee935279b96242e9a33e8652625188afa2526ceba2174c58c27cead2e60aa571d5b5af54adad3d3947380cc5931acaf336929e4cbd59e5d5594db611658
                    else
                      if c < 4 then
                        0xe1c5494852a85d7d7044b42d39b43a8ddb32a8ba4981343b68ced740ed6da14d4b59722e72aa2cc4980460c8a1c71e1412f63526c1972290fefcb1d6043998bc2c1a75d2dc107a78f5055fdfa0f9d0a44019869414d11835938bbac6d4d963a9a558edca239198d3825c2317f2cc94a53d4d73ab2a3244f07c688a0b344559c305a34c837d41891956824c2850eb674c428aa67e5ab4e76f24a5289340526bb95f40fd8547300b0ecc59d7c41e8f80213863f648be4a75a90490ed1f4771683037ec913a98faa0d75d81641693652513594eb5e5e442e630bb24e40865493e2230f4676716147744ca7ac4610f630ec914b7650272157290634d1e46dae9428e82c00238bd6109a5839ada5a7ad615458e1ee27928c68ab94ed53303841a89600a172f56de60c93852a05c41b89e806322aa1c5f3d4e0b06008882b19467c8dad46a3a23962f4933716ac148cb659f8671692a489faa
                      else
                        0xd60cd3666d9212c5d88855e0423e4c0c508688da3a41abb6c85f0024429ce86589316ac520f087531178b211e5738d9c131dcc5591931ca6095c2aaa91a87afcf075d5610c46d8852a96cdb292a9bad746825fa480c1c3e01cc77120cac946c6ca56294bf59660a5a9425de9b5a1cf03311bd2cd01a1280e983015272f5abe742445ed0d42208498e9d2af170a1aa3c64ec41286da96e0dc515d7e6cc8ed2ea8651a89c968aec4ba5e55660c4a2d04428b0b0a25ac68ad9cf34fc01c6e4248a253d1850c504368e8075940069120b71a173f1142e7f1e4166774aa46f5c7a69b230490561b9722721259adec072139a8589041504ecd03ea820b437c30eae895a880a0e66525951c4a1c892472b48746387dc8014fc41300f253270ddc423089b0386c48b626c630e46e139f850cf8b4f546db3ca52305a51c1236ae64644cc4370d72010b8850de8845cc6474e137b0f830a330a1bf
                else
                  if c < 7 then
                    if c < 6 then
                      0xda8a8bebe20c5a95c347761d5f62c8dcca2b0c9168d2c8617502910ad51c788096c45b5a516902d7b95530cb652c651c3b74eae857a2435a10191ad7a6930781e1f02bebb62d3a53e045648280a905f2aa4b3ec0b0740000dcdf0e270290769a2964106dd38b8ca91f35802773e74945629b326543a63a8abd96740690aa28d498f716047ae85db594ee52be02fb764445457d5e636522ec923edaaa5371152604ac642048c6c13b110c5a4812deac94e015539d545ae575343545840d34558453dd1e94060b69cfd5252c097ad94dc54d5ed1e2c2e19f046f6d95a93646c67b0a9d739469aeaca1e37425dcb02ad66a2a074492149ec8a0836c9d90300d20a9ea0e30ece421d7d8b12ab96d4acc0d094d140aa38283a42e812837b028905c02e112218224b64a92d887603b8728390aa0db215c59a3906054d3767c59287085198678a170c9c1c1a718ee02888491509d45317210c8
                    else
                      0x175e55ac7e7a21e29e4327823233e14335707701cb031ba828452ca1c24a3ea0eea54a0166b48f64c4d52f1c5b10ca9567531ebb22213a1015841e832d1ac56860ab987130c3d0495748398526a546c0b1714acb6cd99db4055b9ab5ab024c554dd2c4964cbd5972720456334c5940907449bf4a9ceb2636a891337a2b5ac29a3e114ac1d690ebbc2cb0a8fb5495bcb13c53cae68f0c7ec81bfbf6a243babea0422dcf92c0e8f59047c70b931ea978eb14de3146686ae9423d1d20d2f5802821a73c49467327b794dacaa6c3113c9855d901ea9e13b448ac1228a4502e1c8cf5404d4f929af144d1ceb31b3c7d042e538da82871ab33ed8a0ece446aca25baba2d9a60069f4b5346384b8350b14ed4edc6ed2c483534253aac6c92237d1373840a0d097030d2a9e1b2b319f138ce0b2a415488d3c1d2b3689ad4aac855d0ba51f9070217a308b8c5c02720233ab58129704358775b01e
                  else
                    if c < 8 then
                      0xbefc61f3d407423e18b60e079b757110b8f4479976e948f263668cb34cdaf40a40513c908c842f85500292ba8b8bd2465a66d478674ccbaae94a87e36fd05182c1f998021b1efaa878d191b04a6c0428120f538879eb19ab8ab1aabdf261051515a4f408d56eeb6044cee9488ca3a71202997497163ea9011ad28ce42eb95c7840a7a11a00f634d44358903a700ad493a7afbaf8a4716e80c48155ecd3652e53565c99a10edf40322a9a1ac69f05bc41187494aeb2473c9a80b3e49e9712d97ab4dea61d8272bb5789901b49955b43801e5a0ca82153123e30cae1470896a6c0fa7d16ecd4402b6df048f6d8942e0e03b1d3e237594c422821a35f9d36a824635d355e02c04a0023b4629409141255c35231f5c3cb0dba6b5d8a89131e576b5c9a3082ebdf0148da3b5710b1184275370a87b503780a80b3e8ac585cb24694230c8a1c0855540e3d6ca2ba12b0229f0b30aac6a1d0c4
                    else
                      if c < 9 then
                        0x16ad78cae2341328251591c1d15ea6943844299f2c8c6827f488b8b5480c9417571b94328d80c8612a1f5e25c4c6c0b421569d53ca09173f6acbb4e46157556d5a78e8e0885935f28483d8a65ed0c28194033a0ae8ed676cdc29a7015953ec21260d350834e4443bac18bdb047428762f42147c16f2952826c0ba922437544e1a1830284b426f3168b688f9e60eaa2c4dfbf5ed859b78b64bf8d6a685200d3a31ad6e8d6342bdd0935b1a751b0121876eaa5201b2046968c378b1f9f9a2ec1b107633a80fcd3f2a0cb84381a6d66410202473cd1662a0c4d0c7e88a14c27af1160a96ba721275abe2d736208a1944d98fba1e25f6d1ef35066674b1c856199c611cea25d900490dc9b87023e086c8f8718aa615044d9582085fdeaa8ec9590ee7b3a8527da08c5b0bb2a250a6e9704f9c8c51d44de1c3ae421cd7ad8a133311bbe64c95dc2d628c06d55307c0dc91f58748143d82226
                      else
                        0x10ce52075a1502abd0d61ebccd739450da7b24bc9a8a264a1d744998e3c71e64bca341d34fb4930935a0f3c68f88ec433170e43956d1dc8557c0004b3a44066d288f3adee282825515af3ca38648e4be415d12b20c9b27464c305be6120778912d930966bba3261d38a8cfd5a0edd1108cc21eaa50c51943ec4786ca1c76ac82d0608d5153c89631baa0114247e5324b550ab8d585351cf2a217c9e74f8a759485b3499e7201db13b352486f7cc22b15aedd10a96c4505445b342290da83abcebf15653c1803d198ce89ab13eaa5916ef87b2223ab6cad64c344855d10cd39612c09c56ca432eb36d7c54c39a94062a55b5451d022a4480e1c6a2ae48346038472552875ae22574d3190b794db6cfc6d8065e53e2f368887a5dd60ac6c09cc00e7c9802584a1289b42309499396466974865f2898746021f3af035aaf01860f8191be3cfcab1012c56b7d736b8f5aa15efd5815139f34
            else
              if b < 3 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xfae8012a23b38ab1f9a96cc9a34164908214638eb2ad73a901ae908e1c1cf13417b772685be26b5e12aa20c1b7d1878424240cbb441b5f1a55bdd6252d280d1d25469827afaf69ab93a75d829f1514090fd6455261d2d344a4100766a8f62ccea6b498add6c3e42e4b45f9b4c61f204451dcd4f1ca2b414a0821535cdc80cf021100561a167d7d144de4ccbc698d4820ee217d588b86e2ee598c2db38b891117467054c6a9d426b672c38b069dbf882513170ed4a85ea8b244849e064b280509c99b971214e9a6748cbf0a80911b37e1931ef29ba2ea48de3a105a7a2963cca42c533b70dea20ae88a6ab059095f0205e1206b0110d5dbb0159003a3347111f6c308845075f48c654198018328e154120094fcba2f8c1e50899071e9291d973db2e1d040d6b625531a86eb18934e5c936c4cd8902ab26a17172b0cb071a627668a5e253c684fc703a8753a22155f355952f54383aba9
                    else
                      0x175285acc92dc5cea41d677afa4808a7a71ae9a4b5485852b9423272e2535c9610a3521780a02aa1f482f6c0416230419023800d1865f601e1089b1ae8f333eb40255556aba2f087d3b0a49b05a3efc690a5788335dfb832be8ca5ac6c1dc05d2148069cca5a788df62d302c841283431258e029281b982867b01866d1dba0cd3bc17ef051c1010f9e994a4411133d38b1746536a48d98d9111942255260f239377027591ac8cb4b304e0d2890300b57d30f10721164d24926aefd3501872fc5825a33d58c1018befd1c076a660ca77a48b8c84da13281cc22f34013513a394ac5d2a896e621e2adee9c2402c295e11d821c45e50035912366a503e035034faae4cdd5084b583ab9ca0817152f60216364b71fb28b6ed9d0d005deb569c166062f00bf6d643294c60236384351038f8a52b5844815655e93710d35c9194fa87d7aa00f60c05ec5ad4b47c751a75d2cd382604e8e5640f
                  else
                    if c < 3 then
                      0x512cd48409a80ca10173b11cb91b62a48311483daf45941ac14d05808aed7651453b0abef28a12e38340c0e02af3e84d4f1b01f3e103292920f5abd394a8565a10c7b2a60e7ec53c65e961aa74990dc9b153051818a854712925725c25b8a7591a0f7c8291551fab9a96917b8b4c1f32c5f17042e0856e644d1901563e035e6a307325187b08c251896c4c7f31502af58f5a5ccec94bf05b9f54e4f09303e5567b08c5c2a9800238ea95d8e767d7940c49d79624b950700292f1ab2a58caa209f06fe0546d64eb1760b53032ddb0f069165d31dd50460f46251d74baac258a2c42aa47eb283c78443cea3280b8b8687b8893dc9b4cb1b46775a2480820fc3b1449d38115dabbcf6f337d53003b53e1b710b0c3252117d71ae21e07d79c9a69415932870d8c6056493540852578ca9de08b6ab358258948901b588c9218a080e99a3d75a0a46c1c894a4a42c4350949a0b061c249e815
                    else
                      0xe97485b0d40054f27d946a6fd406e103338797955841bb088314a8b970c838c399cc145d52f931158ec14459a54bcfc8a8c1eb36c98a02c0f2cd48d5881c216902704d1025286c958c12ace08f35931a48c647a8d95165a11821bec51077c72188b9602ad5114ac2118152e5712c116a38ec7865589d04ca53d906051d7f1908c4b36c3c5d4441124bedcea34523b1eca2a0584cdab400079a34568470cb27479b0ec38b61139a2d30fa048c160e48845bf4676b19c01a45762049d30d44bb9b845e8f32d6e123250908934ab567f6552a9115433349f01d593902582068ab0c3065fb76af901ce4a0da05de879c3c5283f06adb149d208172d80e1ea51328a695cd5718994b3498ba6804a2666366b4aa62733b09d68a685f01410f2fc894eea242535ad20d5132165824d5271e7b7475e5ad1c6a49f2b3a1230efc33028d61d15486542ace58122e4064a24c1f17ac68d45b16d500
                else
                  if c < 6 then
                    if c < 5 then
                      0xe5b548224329e76b9e076614638b6614756c80f2ac58842c76c84aa66f418851006391e3aa18e8993591979278a972cb742101844891ea266fc24e09a245b455ad90b053ab13673b43484421aa1837645801100390373ea8fb0a6782c99ed695924a4e428875b4299395c4a68460141351a6ba051439d81693c0baebc41113c93a3861d738012c1708f9a04dc6b2764d903a62ad2703593dc060663f6c22bc608b9344633a73d870d037866a64dae349175874643c12973dbe6595900f5b2698921334d41cbc52b82cd1290f4392c834aa6b2a05a90160e5294c323379e932f08b287ce13b32731001111152d753c8c5491dfa990eb04646422c91a78c2342aa6ad3f8035119610078ce0511ae281b8c1210d242ee65e556e541155ebc48e3ea242c79b5c7f0129b2080fdf008cf17b8cac51631e64d904534966f40943d3864f6026d4a96046492ecea2c4ca9a243b3914506a1218
                    else
                      0x18fca0f228284b2a6b98d21099962ebaf77628a314180bf144c454b021bb90119128871da9186d80d12b2d0d7408a7c3092295a7eb159578e55130e1155ba01613b3945eb6a1227a87160b3ead695353ebef5f4c6cccd04a9ba88b209dbb912cc06a85a5039299539895aae0666c8f76ce39d8f796966b006217a64c0906da144ad7628a8a7d342a281c419ef88ae3ec6f9a2838593c049acd14faa524ec1b5034c61b4651ca35551c2b9a2ae5364252dc1604e00b04305d298c2f8391022c72736ad778d90a0aa5260f36d182b96c970e9cf27812c68c26010d3331cf242dbb5013a25494a64eb16cd1d5418f5e9de87721e3901e7acb49866d06ad0202e25812007889d914609894c0c29a5036548d4c925470498f070ac831b5e9e02c624ad84b461960283a80e7f344ae6f0699b3ce2a0e9d684c448a5911343a28408b6d9043367171cb8142017c623ad7095e20569b006fe426
                  else
                    if c < 7 then
                      0x21c1a1c51f493c8020b1d320b0114a5c61435fd5ac9d69baa9d5a58976c424c6cf0d9cd139d153984a2b1dea7029a6a52b1223a3161924408a9d712029a658f575d4308408ab166d949015562b36d56505ac97a2ec637586a3a592b42801cac83460e5e4e8319d97a6aceaf5956c9c647d2a116945a7ab5c498276dfb808287442696b2b3b55e9d09387539859f462f32e817ce91d9b55dcac8edd6942c3d3220e5a260517aa96568c9540cac6d9a46daba8efeb9063545da0f457a15a9684b0834fcf777ab117b1a0593254899468cf300aee1d89376052173c71daf0ac27203940052440d75b00b5474f90163d8161c6c0644b5c2c92e38fcc547076d1660e5b408116d038cc44445d25fa06c762df7ef09470eca441431422c654e021010d7ac75360005e74d8940c93c0ab7db897b7ee370c406a9742d28a2aa0e0f7c10ed16b5aeb60d4d6988d16f5f850a28e06ec4276d12651
                    else
                      if c < 8 then
                        0x1766d3b65990b7906ade615e2179069e9158e90d8a2f6a089618bcc4c170093966682aeb631e46f1286406511a50612996ab1c487e96fc01a958118d19b3d1ac5d431d68421691ab3fa4f22161f7d58212099df2ea2fcc8b592bca8ae5339022648650ef4d6e12d86657a19e221a2081cd9fc39a0193f480dc97311c63434322a23302702656ceb7965d2cca03a60b6b64e91b898c022e99fcc485ca973024f0f2ef0a08671a219bb3444aae72bd95cbaf9646d155172b1d5d36f2d1c2d6685560d458468e1f49c09875e16d6dd58d45d9aa8718b2235002014b6520ad01d2b1d32848a736f9530344ce0699989ae04dcb9b3202f725cea29d4a35c5c6a4998f7242b10308998a810c756a69152629e1a83160170a5918c0941c83048cf3a2c0aed44d5ca076a0064426ecbdc88d00305b51809b0af03819784960eb0ea0be0aedd134d1be483d158a648813841c48f493d1153895d93
                      else
                        0x762d45280ddf0d41426b250a84a165b80ab3e9960f5982a7d4e329aac5e81648d6c424de0536cad99c861aaca621c79d9118e093eb51ad88f414826e6b55601b00708bcfa69a9ce567d71dc36b286b8060442572b86a9850661e50ec15d44d97d5551a6bab4a0b4fa368542368ddd39f7590d025443b9e8a124b50cad64520b4434cac8666d283b109063b5c0999a02682153a8811d10f602d2b0e8cd33362d31a340966cd2d0e4a1959a6a72754a575ed966fd9ae88fc100696244433168454371d0108a9b18a27d8122e88591571dc45517669870a094478aac8e36bcf1a8d454995c507c78c066d77a059849ccc3ac68361320e2cf36102208ca93a30e7889a5ea67c2185f1ac1fb1457801ae991f811f013995dd077eb6f47bb02359150ea810e626cf5660e37b9430216c294c89f8223d58a25d844c8add14629ca3c88c993a8195254d99bd5c9a98722e702b16d9657bb10845
              else
                if b < 4 then
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0x15963444b9559bf78a5b2690cc11ccd7bc46143c8a75433cbc2ccb1ab54344a0a65b67a85793bf2224782a8a464c2a85214f1cd69c08ed43762e2ca8edc3dbe54191442cd23444d1bf5709fd0a8d6aa9c105402bd70cd534de7ab232863e9354c9c8830809305df0eb744594705d5b8705ee469074c0974427cc8b4a89a5632255a15292e6d6eed53aa842e99243ca8d7db15117d33f24dd8df6439a23612dc90a0b8db0bd4683a04080895a2d3608f587087a7aa4d721498db86ca11877db2fb038403768610128a048283292858ebd034840634e3a1a9c3381c186c021e0e50d46380f1d500c085c203a45047a0b85beb8cc3a440f9b9f1cf0f8e30c47d296bd654b245d8e700099b6eb932e3a29007aeca3d15615d412232b3d56f2cbf9b727ca7a8b04d3e39056a89a3319582ea52f58f37af75d34ae76c82a95d7dd94e955c973091f6c5e7b99a1893ab93a7c40345cde5ee12d9
                      else
                        0x120ec0033269a9aac3c633017879b559592e0432b0306ec28a31620b8caabb7cac757571281d30c9bb96ae65172b51ec7a2b4488be508333ac613876b4d4b431efae072ee44633039eab0c9df7b16627549178162c018c11459bc108c85fbc512527ace0ca9f74d2268fa4ae842703d684dfdb588d6879318e106b211476425b0d5755ed05ab4dbd4a0cdbc1c59942ac19402187945c2a697a5240022d667d02c5f6d8bd635404e2ab1b445e9611a20962bf50499b364b29801078122196c107026675e4ca58b018a82b41c22a0b020cba57c6889fb2b6453b692acf06726048c809a8630a6b96a1a6b1870841c8f58939049cf5daecc00c04e29d2a70049e489e4839c1e919355ef1b3c65c414025232177d389828c18d4b0070f9836e0f6c8aa4f5a6e44abe6c85c4852b18ae6c98d422089300e5421756e36048520b63e7a9ca542938daefc0bb3422a1f06c47409eb8ece842dd17
                    else
                      if c < 3 then
                        0x9e057aea13c96ea2435a5269da22d7050467d3c64a26bdb7d65786b8db01b5128a53952c92f04e0f30423a4a3683c44f9f5db047b2de2d681415648c075982c9f59161970a245870c48ec24f366844e0554bc827144c859693e0524a7d678360033f56038953ec1700f4015609269886f00896af62ca8712348327db1f407825c74c91ad02d61c948c869136e90c794717401a9da391a846a315286999e99a8d30e9656c0b59bdbeed4b04b1e44c0b0094a017dade04627d1894dd336ec6c820845582815183144604de08d0edea619ee05620b22837cf0b31681ca9a19f006370bb31e1afa7200ee51a06efdb00e4a1b1c464076896a127a8c018702599164c6fd99419e1da964cc1797071718bd2af0b049237a3e3937685d2e9368da7acd41b46f6a3d401130580f09451b108093925e24a7054d2a0c0901338d01c81c85a171d19d848c2d8a2651283c631cdb5022155f9d62dc8
                      else
                        0x10821a8439f4082595b31d4ac02705a4c0108e98eba56bb51d52b190141b026b4a9ca08b049e749c235c02e8aa2025eb82c8efae121dcb47eb049172a96374271fd3a25cb478a598a9ae4a54cb649b0d78ae00e014a7a1a040dbe777509c910883c32a56af780ee1206420583655ec64ac1713715d8cd62c6c8e72fa6430cdc9cfaaa9b19591db1b5cf121b3c065457ef50824d0ee29221e643367ce1276e642da2661394a015995255a507cd968a8d060d50151fdb4736a4048fa81292f122eb90dc54b60970d2e7282b67145d438a6cb6653524b9e00ea824daea3156d48aa17ebac40b54b24e52698681c2dc3ec0950322a4605f601cd009d2e02ce544b622a9139e81fbc5f012a34ca6a20a57002a30f9b947c314053eeac1e0629a3a90f9c5452d0dd7869578ea722f1586685a8229a32a762c31f10ced4a627122858a4325b882217b925b5532c44996d36b374704b8880cad4d
                  else
                    if c < 6 then
                      if c < 5 then
                        0x4d742a3828969e6855ebe9c25f2e58008340e4d744d094c90d55092cbe4d591193863cf193188d22539a31890837cfa6416415758692a7b305a1f7a0864c748c8521d709d2b08a60cb3182b2b084ba82b11522684a5dead0dcb09b821bb1e1d75e45442ac0d11536524580d68019bc155613d1f3094f3e1202d4ee8bacaa8068964760465f668470e4c130aeea3cea0de659b40dfaf5f3852b070879f7b726bb06509453e32d1b74401bb236003248f814a34aa8c5b8de941937cce05431b388a56f1fad4801a4c01f1e0ede7d3405843ebcd95054555a996536aa3585de35476e7309765140b2c0e073ee480d8475a4068c5f24a6f4a258a79590ad28e2b9e88f97a301dbcb28524376a0cc162e4734228c999491a5549c29654ad32f3876d59836b38816b56da422a34cce972188d193818a6c55dbfaaace89101a9438ef6d29c12655464a4531b415dda716009540b053412b270b
                      else
                        0xacabf6f744bf4e7cb349a989d120623de1911cb362c0b90b3511b1902a7162cad19286064600c7449a7c461c6a084ea31d68e4e6d121c7b81cbd660c699609386047e846a05a443344a4ee278b5c7df5f709575efdd592e9c5813472ad38cde5381ee438da49ab23780272fbcf9b207a725817d42b25aa5d20a8920e114ec44d87536b12c115051b029543915ee29142ed2b3a21acb9cea29d4941ad22e29ea3aaeac867621c819b4e731792ae9e20650062374da860c2623012e982bc2e4123530e05bc310214a988894f32b9cb70c0b67eb1e5c40950466f813b1a3619146d64e873121a430416a85490c5a1967e7277209ad688a9bba3b2532aa4d6c4c366640d549184b76381c6706ab43820875b0d3d5a92a84d4e64c468b170535a2e30c46bf5a8465f3a43b3d20851446c8ce281e8b15255438604c8a01d2d72f9e68cd5af4999b0a909d590819b0511e9403096baa734a0ce
                    else
                      if c < 7 then
                        0x45e5b7ee94809e7eb539c6e01b2e3430223752844d4242b72d633b90892bd480479c0aac52069124ad46c694f0cfdbb500cea8302a1397390a990af2f00d68741a02c2df965b358b2c12a359653d62306a2fdfbd6cc084f29f35897d12c7ac0b1a1afc62b76c0f45bb527bd2260987a7551bcb29dd87b328e0c894ebc95006e8c1d4d823210d79e08b678490d21b112b80d92d4008830ed00aaa2d7b4964c7d73e6a11d70c60557c8009361090d9b820c02411991f301101a227264756910bebc8d39c9eac43c62ceb9c9711f28bc114262a62a0a3f00d54714d1092d4a5cc1f083898e56d83bd48eb0b9669071480aa88348d4d496d04e84a165210965a7bb6dd494e49501ba3a487ad4d4cd06b474e3962fbb6a39aae2564f38844c8326d3a95d50120b40102755561a28f24ed62b657e70b9b4aebf8a7818f6a1c927b285e309879c0f56c159eb6babb2135a1a060e8808ae2c8a7
                      else
                        0xec1439c0a14688321818d700577c26e5f44512d424e18410c95e0d6c653c59b19abe09746b41a18acca659014621508cb03985063296dd129c5917e76d8d4b1e4cab97e70d972013baa1933940d680a8689d46bc3ac126a98b3508c2eb74ca40c26c5c68c0470cb78e398d96cd6f56aab59ca28426596b2102ac09e98e4911109109ad14a25af0c76a1e160a4a822ae5103f892e9ae68f9fd866ca15ab200038aedc00e80796de4e5052b0acd20f0f714bf60b985fba5d6339f35bb15ac22467f3680162fdf46796e4242742c886291c0ea0ca2826f08b391f6892430013e0a74239f78b91d178f9a877382cbf2ebd0d14a35c44ace2e1a308191da910f1c4cd6c8691810c808ae434b765adba07a23a6ea944f16f23b9b144f217a810da029e4bc8a365308a7d51f653dbbe3d41c1032e53c04969a9484de1c7ae4d534943a68c897de4f4974a8048206559c541acab66e3d231d02d
                else
                  if c < 3 then
                    if c < 1 then
                      0x10a61e26e292c765e50e2c5d495116ae17a064cde663078ca12a51da72882ea4496062084fce78e9e555e09216bd7028968bd65694e4122585dcd22c51d2f3235fc5c0b40ba037a6b1acc0b091104a909269b953581aab2ca4bbf126035880bc0e0a371e4e532d5ab0e7efb30ad235214e664b214135f0d2e9cf74f299a50a4f935f55c0f22dcfb553120a124645a44a32328acc85bf42405410ee0f437a06709250ad80832c0df8c0430fa044c002e3d955944ad336f3205a190adb3951cf02062870a9cfcd56b0246339b0894075026d6a6a682e14901a0661cbbda4591548a0c915281d48c6c560c6aa92fcca242750494d049809e7b99a660102299402b3323893740943beed4329b0099420c2d031182e9fa412a52209910b1a58a86484e34f82e9694695adc612256de70996b37832dc83a1adb41cae7c05484729112d655351c5c5a50ded17b6ec04bc3583b3f82bcf9609e5b
                    else
                      if c < 2 then
                        0x3d7c036e1da6708e58926eacbb54b034b4576212002299eb96d85b4e6d159644ed2308e9043aea65d54e3909966a48891b50388003189c2c0c48b78d1dd69e55fd10e056288010c56448662d9741d368f7701170d913d100d7af2f665b82370887904c94f795cb200ee8d449414b2fa02ebab5f042ab3b3a33e4afeec3607c3d523706d2033c5263e065b980dc72f3264d872c14f8bb6987b77d6479dc12dd8038499bc12983844e3c2cdc1155a03556b487e96956914d428943a9d73ce5650212018caf4e550b30a63d96218a276ba7422070ab3bd655ba3d2e7a190501049c367da5b40051012a73d24127b712b91a0422d450230efaea2d58ba14a1ba8192d7398306b420ac5d3316e9b9db6ccb0e0e018895ec4e87952c39d4cb869eb8585c806642d934b27a4623dfde5b0203fa0811059b150cbae16a4fa946b942c8c7a4aec850c591058822f922a67309019ea514688e14db
                      else
                        0xacf604eeabd4a27d98f54259ca4a0c48ea6863d443527b71ce98b92c814b95e38db915106cea9643487e36886a26d3394940257374991d124138e6479b2f5e321b6085212c7aeef1c12c8949674a54e7810f3f3b2a7d18221fb5ae925b95041a50af563968a145a5308c90ebc41187b8a9d22b4661324b5ab1ba0956c78e8539f2e8d3442b799cc9d3dc298b02502aa022b58ae0baf60d22142ca134929493ca12a6c8f72c2c3a8435830554c3daad65441b5210b98964b554b765a4809d45470d02136219db9b02d0d3ba7c48c807c735aa588a51c29c36984a19c93804c9812930c2a7531650607333a76ba7bc6d6b48ee50282c2df94b729d084af58d4b168abdad714557032f9db0701487ed412b39029139cb210774d56c03ce634156897876736b2cb885744a055c8e908e050bd219540b75fa35509e1b094c8b23145bce1cc9220b53a6df7a121cd2b0a8218340581ad3c513
                  else
                    if c < 5 then
                      if c < 4 then
                        0x1543d05cdaf42451ad3a70e1da2a54648b326889019416d03f15ea31a512426f523959331e88389280324e6a27525e601754952d32d900b793aa894c1d3b9817941bb5802453114010848464a98ec41b8b42c5cb8850539cf99dfb03c7163619d083374e4dbf1685a4871b43b6547b05c7cbb8848d2d72eb88265d1d8ab9c68ed518bdcb24e1a1aa6020d9c316588254795863c413491576420661c852814038258d9e15a1345580a08e37b21e61716f468388a8f1db328c3ca0a9bca60f2b009f4acb14c19a550e3d53e680a64ab959dcc4878859264a430492c3c7955e69aacf6933a27853c49367124914d9b76216be4d6d4b6bf0d196a529c430768fd0031deb6843d8a77525b30acb4c9e26254d6889e7acaaea720a259cbd1618835425dd95009a9cc2a79421827da371a0970d3175c4a734119c9030c0e6b27025815445e2ced9ca052c453037ad86166a7daa881e3b2e32faf
                      else
                        0xac1be5079f9f8f61ad88465ca90b3c496bab8d0e12cdab31c756a056e94bd368014d1ad161d6210f1d8ca4f35b838c912f563ad9c82fab24242825a7499d542299036d80c180a53b0978125d5a0449d1c6efd299168587a585dc6439d23306595f372a699712165334189a9328e2c674546bd1d1da60593e3c70ea57c58438382537a786512e1ac4a358265e4a8011472a38943669c8f3c7047514bd028de5142026596a0acc1f92fe42000d948634bc216124458f3e6d24c5076b9a71743ac9982cdc18e6bbe9d203924a3e8965e6aa14be401b48f46e5c287094a96928c46b24b9e2905dbe2ceacc51c9e11828fcf43851988fb0f62cd5e7d71eb94dfaa677c63694d190ebd62f96246ad577758d073c1c22a54e91240f46a9c64b4d0c8e354d5bd09f849e4d43e94e60098619356ae9578e804d257624c0002ab86b22b066c33e3dc8318489a6a611f183650bbd5108eb70d0e0a4
                    else
                      if c < 6 then
                        0x150506a8c66484e8082112fdfbf52451002a264e05754cc16ccd2d735087cca89205c6ea6192a2bc521543c100109a6adba502974c699146cc622b3f5960a3860d40873df853074f5e1408985a6c00391f6f0568e207d13056f10423d25e94f814abea59cb7f3051d3e4ce0d4f7550b20609827d3c9b3565d6a8908ed8c0f44134163d9ba3160f4594f4fd2b97899d48e9dad731302277758da0c1d534681de0e9526ed12e922999c39c595439a84b27118464cd7036f6c05c861db440a286822e20fad7c01d888a353385254ca2823a13b864294a914aa60a12670e527d7189829a4f8f3cc13b501e549e54ec39494a2bae4ed80875a31ab730c00b6e4c3c48b830880d17cb8362ea2af6cd96b5256019b049183131bae197a880536c33da4920d4c0120845ce143736b27d23cd9b5e3f283332c82a05a316eb9a84e4b96b61f41484081b568e888bc60800297459a40a9924901adb8
                      else
                        0x11a241a4bd7b3571000f4d3c6527b720424e445bb235c6c4526102f9ed032f7c7af064a906218d02c992120425c015aa5c175ec3b566b466ce882e7564ba31876ea44c924b51f6d3493b71a152d62bcc045d9aa0c329b7745030f829db9308d179e727c1d1bf1ddb39c36b91814e633991e51723261958d166d952a094f73660b57642237bcfdaaa5f641aa332de2d908695b3c0701752600bc1420a5a0a5c6c5428092a80ea8d93736fc3921c193b4ed44518e01dd223092811099c0c17402f0945dcc0f25bd835269ada87888c7ce4cd98c29baaaa5d1a1067d6d1437560090e978412fcf47c12208b175535cb3802ac80e900bb26863094e07b64ac2b5637185d970ac2043361a32c1506916d718c78f46ba90919016380945986917abac206145562f572ec579e88e859448d47865669ac91ebdd3b9066ed91d484849451711b0ea891168c0145c244b42d142a20d2a40a025dfdd
          else
            if b < 8 then
              if b < 6 then
                if c < 3 then
                  if c < 1 then
                    0x14c3c05e24eb386eeb881169d53873258b56f90407154b3794b63332c624dcbb693b5b2825547d657acab022923b2af0c630904d6cfde21191eb50722453c5e681a632d5b8aa7788347a298426cc9edf324611ebd0250e5664517791d6de82e14e0a8823d922c9b1754f9acf5ee85361141d605416e070f6ec13b3762b9acc125c75516c0214644d952c4869100f3e15797926ef11470b1c0b37ee504ea12644b8a466318cb170f750a9b914d4f5341651951ab0c4a24f478064761d12cf8bbe98280d42a82960073e41184348860ec600a62125ca8555c022ceef1f7736288329611009366b139213a63ef20ab5b70f371cbae4534041af663022184062c53c3afb2137d60625308ae4a31fa46960c0f0c1a8b23728bd448e2e5f236df16b021c0c2cfde0350fea220315bb48ead95f0cc0e9ea77af903720b0198de19dac6c851721e69e1f2df47942928e4cf9b1b3a35a184680d47
                  else
                    if c < 2 then
                      0x41806849d121790cd3abead031b66963e64a50a4977ee352f6e5966e0d4b69605e93748f01f86f118916c93220e4dd0e005118d726273c936e9212d45e8545800516b0c442830530406aaa276cf502664c92cd884854da62a7bd80cc3de061e4087e0c9d13178c8362001d8930e51e5ee54073f5850224b90d34a31c124f5c4099c157ca60b172b1a7dcc2848008430a0f949ad2c8768ee89a78e88a29f7cbc5b45838d58c51b7a8aeb324c011900cc1bd7535acb7280a48706ea4d15f75f06476192aab71d20125a7a98030aabc0fea0f3d2a0468ea19b2b2317d75d42b803c0105e9efa291af7a0d88455dc698c4edeb306f06540593d4aa874d432e007bac22539abc7de6e344cbad4d82228660ba4746d5e3a98c2ba4e16993639d8eaa648881b6dc343221e2b2e1a1a77f7558356f5d4932551802a65a4e1841b16a0626003f1a8af2afe3bb2260d4847491b6bb2185c10edfcf
                    else
                      0xce5aa0450584ae104bfb0b584e457aa1738f84942c34d0c3c927aa964c79d426e2aaa6718953a6d98e8e86c0ba53c1d17069426190c48b226489c6d66515225448802883caae66bab0ebc6b8af82a0b9e0dd83350e91050657d85aca5aa2eb980c050d62d5a791b7202a738b0ad60a6110acbb5604d8b03dcd65f05edaa93c84ea41d6ba2650d38068c0b66e8e592a034886584590372025c54d251141b2ca5456223243a3dcdd1b3445f0126c469d7ac309ae4685a2e8388276cd55a4ecf984a69a3956ad1840d116b29e89e07a2209c012d4d4f416ac40957538040a09aa631e583b13c98a221efc16f0a4d02b2de575e85fbb996c7873560d02bb39fd694b1dc3976a983c0bd65040c85e0830d7b264ae6af3a616b1b6b2a800c7afc27f11da438083a2381dd999119b508876a49a4b51c964243d12489cc72c2c8d528da113a4859881a3af9618a80da4f2951b75508d0841d4b1
                else
                  if c < 4 then
                    0xac75a2b093d694420e050597a3a272028241e1b5b318e38b8f5408142e01c8ad96200f2e951274db5968e5096075d4c05cf08913378f3b5972289a961cc97abc439ae6a4b58eceb912ccdbd41245db5ba4aa502eb204b3d44ede5d20511b77d26096391346332eb5144e9bd72f52c0a176a3f0499a58a36a22a3c168a38728a5d1ab670a36b052dbc2439440f57991cd552cc0318141706fcc6f49358b0c2245b69e6142c552286f12cce8521441201caca1254f9ebb715caa40eba4c0dc0297872a1c136e9145ec2650a2e50c10024d0220b8b52b8282c6415564948b9e01b2092c690d45959f7aa920a9168162f1fa426ab049ba850b1671859796056c9932840c3f2a40e26752158b6ddcd1d55185369461334bd257b201e521070436b41823b6e8503d0b4075f9cd10c1728e90a5526414360c726a8851b538e070e0d75b9c994121298bd23b6981d8ba95590e055d643b00e4db
                  else
                    if c < 5 then
                      0x528c550c411b3c3d728090c94a9214f5d5686b313ed0bc2b881d1b441d30c3915b572f41a4852a19d2867970826dc21caeb5e8b0265532bf68d8a9f2c221387eac130463dd8b569b3aee6d2750e97b6322c04d6e58329756072c4a25ccc20994c18d19a2d2e65b9b9e05ebe294d5c152861aac0d13849378dafb71aed86a30b90483dd460f2830384065a20aa8ed7450a4a7a49caba786461e121c5205686893269c782360abdfbf59be0ae0158412c5dbc1d02c480494e5aa758f0e1e6473f501a0c46d6e3c950c8035c1757c23ec6e87ad491d7977882e0c7e49854dcc14a10a72ca2b5e4878254493c6cec111080878c3ec47a0805c09115e20068d101611ec1e7a99a579ee080b5f585d34179f03213051a75125ac64e5c89140d3b804c9dab565e309142e95e144631eb8c8a4509011463c00dca736dc282b56fab26a14006a817d3727130838cd685529efbb7e2e5a54d6d1c2
                    else
                      0x12ee8c7cc82aea171c9faa55aa11d169a5b24ca5236d551f06750176afeb0c608e6deb6de0d93498c82478170f825e42e3412ec5140a85b50c519788d9aa94740093a12eb0795047a456006a06e0c5be2e626a7af6d79728469333100c122c1c7cf6d38046586d6d14ec95af60ddacf94c0fa602486d07ef949f4f4a63c6a5ed3b36f585423199910f481341e8e6865e99a9c42a894ac15ad3aae6e9011634244ae147918c542a3215c90c8ed97937c3c2a25948acf9661a0d6e3225247195457544b962e2dec6a89238d4ec8d90620171720aa580a03d120a0086119a32aae26cdd900e85f20557d4344f3890f4e7cc455d3d789af397445802add387c2572260f0c8e826cf9b3da303025b181b698827761b899d56a002056520b226940512ce8a1c723270089c3f54a89c21e1554e9b28a5e8312eab44ed6036a85dcd7ea6da55ac6243016c8df063ce939c9523e4c4cf48a26dea9
              else
                if b < 7 then
                  if c < 2 then
                    if c < 1 then
                      0x1ae0e887cddd3e9d88829241444ab959024c5202a2c18ca96a091c569120b49685315b35d963269cb8b828a0b5d15423083265474294215581481478213158302248958ac26ee841e994b0156549cd6ae8d99e732898514c8c9822659307855c416e96baf40e823e6aa1b21868de1d106d4883c297453c42bd30a12dacad284385516b476c1dcd626513df8d42a4462ec958822adb5642d84462c40be6722a9a70fa8d081070161e60425b34442ac0591dd2a5273c75193084309b1f6d64da4b31cd447b2d3d9426428c7d759336a5b04b4156e5ea72854983746c23eb86a9a07d53420208c2b6b64de5c20a037179dde1eb1a1e525e7b95556cc944d5d00b92583498fca3a8e5da3a42928cf0e3af992aba258a312fdb50bce31051e4c66a2cb1fa375b104708dcab284fa9421ab3dc16ac8fa215e3c70fce846f7ca4ba97caccb09de2b7cb0b12beb12c8995559231391819af8910
                    else
                      0xe0cc3843e61a40f6c9754665905e1e40300fc08fb1526a5b256dd71f5ee9aa560db64f7c19925523926002eb7328cdd87d82d4cb0ced8b969c5c9a97df17040451fad32b88396ac5ea25a351414edbc151e158123a232768cacc48354bb506d3a99c491bbab5c5de6f24fd61098d956f60958286e707777d45534dc0923e417036ecccc37f4e7de904dddea5503d7af4c1a04560db6b8fc0db74989bab6adbc5841ca86828de5d78a53146289a2c947a287321a4b10b4194b7a44d8036f179f7caa0830432b4c9b58b3fba04197bed2a841ac620caf72cdaac560142cc9e3c5e7812d3f5943ab6a1d106cf15552cd0dd41b68a4a9c56c2192d520986fdedfaa3ec3b06d95979581d0598e49d90a7490e60f1658a7483540a0ca5e36a3026970cbac62564108f661998870a26a8da488bab8e3420b702b4656b23a8960a89cd5fd1a29c55b172cdb284addafa8418a814b819f74d1e81
                  else
                    if c < 3 then
                      0x96fd03f29b30ba58ca9021a05b5ce2cd2248c7b41c3602c14e1755885c334a8eaaca58fa32626725516c2635abd7aacd4c44cc76ee2c9d6271aca4265c4f39159823b78b98aa492991eb5bc7b4ee3b7c0a2820b2cddd1a3052a0b2ae41ba806d86b710a85911d20c344df8e69744c316d5aa23cbe9b556eac2a18b8b2db95cfaa26b685f3d0d48d0a28cdf7a516a2a7805316a685178f6e68c9e4c8c5a4158975ebce1e4630629a6949343e65516032cd8853429946e00e5d08094c166324cf0971c003c6ee0e26889136b741994cb85c569415a24808db37a3adcb48907d93e843915f2a5032c72b35bd71b084612806b72e0b355444c96d102a8b661b91a8ea629b4e5923707c3574f158225cdcab6766e4918cb80130ee8c91ab58a3f18662d03072fd8ae8b0224c683b922c934e3d5e5d780dca9f5cec7b72eb69588070e301a3ebaa6b7e7aa8cf6a041e8960800455c00a5d05b
                    else
                      if c < 4 then
                        0x7f01bac3dc4062c57b37ed652b9d0dc5d82fe44c7758d4f3922d55a31054186b6cd610fea5ea92cd60461543d21640bc9f547d02e30b1c7f146102e942206444a19715d54e6aa2fa04830a309c2e1ca1479183163505204d54d23536506b865b9c260301e06f204aa0229179cf110a424e4345b4ecbe2946e2d2b42ada4a94f36433a1bb46e6d96a0f16c248b172809423998e065964b360ac2f281c49068d59b655cb3244c742bf68a82129c1b32a24ad89f459018a7d7d61e8582b64b400e271c446b638304b67551f0ca6ea55ad8050aac9f9a0d0e630bb6d00f08e1c2398bcc2f4475ba5474efad2d716c856b2f5479166096cb935a8450c2aa921b09a87e4a465819a18106214925db112eadb03a4b13331368905ac81353ac6855688a2e982d7c88d4031b0d982c5cf08d5e583cad9065699c545cae98d4eff05842b4613905c4302c2702eae084329e8900d88c95097f601c9
                      else
                        0xbb019536870b0f36b484d7df4e8004adaad05ba3171c015962dcc598754b30ef1754c11a9bf1e54725982529469160599931c2684248984854743a8a8bd85ec4426987cd3a4a5c62b9f6871b169a3317cd0f30486172d66a0a8402ed8a67f4c7a894a23908d364d6c08e853212838bb2329ac4e22c9a1f09a90047c6ce8d646a04494f181025ac98446884181d4c5b09409e173084822de9a23b040464b1c2367d5aba40371ab7b55d9888d290129e85040a11ee04691928f968a3211c760027d3465660fc14b6644f078a05d345e9a1c48c7a0a8826acad195ec8d70da48692f885ec0baa218c542a89b0498c9ee4f92681971b6f7ef489875bb03edcb13af025bd3a2adad008a18e31599118aee63052dc0d721417bf92921af953d2822ed1d920a917583efcc3b0a01018976c3bab4bd5d62e8d68276ace455a34cd2b2983dca10c9d5aa523411d4a9a1b20075466406a28974626
                else
                  if c < 2 then
                    if c < 1 then
                      0x34728a261a2534eab9f1258c969312fa365329c06b385257afed4d630e60108b910789313123f4a68f5d10ebc52092d2885945e6a6e5b20ee6484a92585d777c8c6c0da7597258c300c6a3609870e60923cf9b77170452af94a876e4e44640d40550727c86cede0b4d721257871faf0126d5fb0f56ab451c52836f2a926d58409ae02005a0dd395bd59928baf49111ca17926f0a3971a1531d7e01ce08ea460e108d71ea742f0a10395b098a03248728c53b0513076c7d0c2bc9ac9844a40902b5125c8ac11189f2298ab304801501903bbf44c8f26b2b0b6b7cf9c28414145929796bc1e21870a28ac8e706484ece2d11ceac245a78a8dc08a8df687ddb36e89eaa7846f180495c256d6eb487a8239b921e0d8bf74d606ad87ce48b8f3e607a042a8e5a8f0609098b0a5d075ad2e8e9f7c9d51edd0513c11c9c30d8f8201401d61285e2359493095082fa179749d8a520d8caf30e8b
                    else
                      0x10062c9a6df5120b0ed6b406942687c0bba9446c57ec192616a580c92c50bb0ef1f422c36e05943c33e72791c63aa53ad36f0a9d1f48743901658e846ceab2ece5d21436bcf05104010f1c8dbb2d1c3912808b3b85ad5e1009b1644f940a7465c52655daac24f6fb986b619842746c74b3215caf7a804b0027169e59437763ab14a40ed2f45043d774dc1414aa8bcd9274050591401c52e5c9e0549bad98043ce0c32a3a662d63f8031ad63888ab776ad1173b783da0910dc5bc25483b6f6c9582015b20c7e6216ced9804812e4f96e24ce5b392953a3040073540b96e180de0aa8530be94abe2a39a443f61f8260383261f60e0940b9c8c5afad1b432528c4c02eaa907aeb673462c6416aab09894c52a2860a040d920587452091a708dda8919802b8250694e463316e4c36b4a50288a146b79a4cbc36006dac04c039da85405f40eef123401d3c10e099a3161a3b9b66453730e942
                  else
                    if c < 3 then
                      0x998d20a4d5d02b5e7d1890212b886e04a8c36639bc0ae088ec164c28f45c014f96019000d9744757b374f1317c1089bb852d18daa78d9b4d2211e9c328093000e4bb4fdbb050d40a386bc25922ccf9c7cdc4d87cbc860b652739687eb41735179fb9352b70a7dcd6110dc3654f471720969834561b8d5a6e55b872cd025830b0c5f425c71edeea33b58717c0f4951c08de4930d85552760dd2517705132caf802a7a58768e9754b0712280cac95c7a5da820d10c5abd663cfab3a9809208505224104d0cf85cd52f9c265604533606aa16133dd1eb114cb9aa99c561b5cd817064a9208e8e06726411870a45d84a1705008ea3ac94bd0a53c9e4307528480320cddf7411218b29eb84641a3518712e9937088cf4f4d41e16013b87282d5232f5e9b491420f18dd72f8825aa11335511be4a1b16ed5c3f8c457b72eaec9756ce1cdc11abb40d18c4480aefd24a762003558e505282a97
                    else
                      0x58a415c921cc7a4d200010168104cc4049c540a04d20b963b0ce05ae5481b9129f0aa35963b0d358349b0a0b95aadea47cbdb00886d846a11adb15b640274d2ec02294125721750048c805210e8cb590522ad970d612f8f2cd1f7a9094b0b700b0b7194c94e1da9f694e1ab8cdc21b6e9aa388d265098cc5b0eb65293f0f7535e6ca6dba4b3dc80a35d28c067d55ab099e0d74ac9584b0dd364d7c032208ddae6cade439c40229bcc4cda8319c152566abfaa8d50a5c26d09a32cfaba80a2d5456d44d1c1250f8762411663031702f1e99be1ccbb5ac81c30c9e90d89324354a9df08c09a2081d7519894318381118b5f684c2400315e5c5a70e43216a08876762cb0018013632485b6540b1aa8d6917213af5f4330a51926a49e1eecd1a975ea4736add83181129166f62484c1dea12a8c7b14a7c4ca623900a8b41e119ab9d5d34c8bd7aa98d211e49486807623634596a3871c50b
            else
              if b < 9 then
                if c < 1 then
                  0xa0dd46e866be9a129015ed63b8bca83a05110b54585601bbe18c2e80307907451b852b0599eae7665a34a964e8d8143300dd358a76e29d2b7e8b09972eb89cee40dad62899465e158922181eaf59daca46c8570ea82ac9a9b0532e457cd8d542346b28a5f3876e48a182230bebe3c068c03d07efe02970fa73e5a5d195bd350c12ee65924f28e36289e5dd4b0d303274a5ba1af4631a02e3836a6849e267e01c3ced5d21200f49862a6d7bc70527ba80cdf7b556954f165ce5f5053b570cb94b7666229465a019a0924a183eabe4551294113701e50786d73828824a51d3dab014d2916ace5144aabb28361735184a0dd282e5bbb93e9d40408ba6080e39f1859c823164d967f6e989631dc825738b81526c8307c5500f936c8db84c40aa5444bc76c1030a02b2a37108da232292f2558952447f1ccb724ea05a4a6d0d40aa20458626e91495d81c4aa861b32040a7b458eb9453c4df
                else
                  if c < 2 then
                    0x96e0544586b4146d3c78a30b343e9c0b67672c0c84c6e4394c67565781a5566c6c9d5938614113d21f420814d9caa7dd3b25018145915716aa14cae249d529784a9a554513a96c53b500ddc83a2dc179ea97823e9ab9b1a1a23c9d25f446201585544d2100074156b046f49401255960528d8b02841eb068c186b4edd7781c0cc8b46bc2a07d25408c53c05e82f9d5cc205a245ac407460a9ca896f0f18c9593c1421de189462e4406e4256a6ec83eb6e513266a403a58a2c126d6bf55642481128415a5022d0227c616ac1d42e36c89ac10ad81a30cec198a6c3b426a4ecd50ee12ac140b037aecfdd4f15f9ec005dc28c0c7d9967aab32234d4b083064134b14caacdc784773ad181ed2daf49246a0386c8d420967d754d90bc425172722e5dd59b228881a899277059d91727ac081e9ec2b8c4eca966dea4e6e50fb72a920e052b8fc3b9019861d5c4d85a507330516c905c258b7
                  else
                    0x71f0c94ea2390044e50ae66fdb4906f0cbe19bdd9aa49116d543cda0bd25414158b26261650913d3290cedc4db5266413212025930e7dc3a70659454c1973221d9914620057ecc1a04a45b2d58459c7980d7370099b109f54a584d10e8e484dfa0297203ebb4d7da62952a206f0fb7732c6205408b22b06430e2c124986d19d3d7b5191628bca826c21d869040ddb38a25a81951a5f01719047f39d832f02a920e499522b006982ca27933609a9b381e79426d5f554ee199e8d30c976cfc2bc70949065ec9c890a19a4b40141510b4c0a45aae5940072c5a04e6ebe0e80fd7ab58308352a6493ef0183291c4d34884da8a89ef5e3d4d9c5bf495096ed06cd8f6eb48b474c2cb331330974255e62d0a597ed913558cc9216f208597cce288bd2e596898043d7c94d923432b1522d70609ae8519a3341c8ba8e34914a8a507ea8e9fba79f33853e4a7545444976c2f90aef205692f2413
              else
                if b < 10 then
                  if c < 1 then
                    0x149cc194513c60341867ef95b742e198064f150fa00ab22392c10a2d05321734e0446ab4b3150f9a8bba8c4a46b7d05a526800b26e5f0ea5290bf2f1a18db45e14a043e5cf4361750b2dd08d0044a543cc668aa8d81d2841030a152c0d1204eea89e65dcfa89a3d17114b921ad2ba432493997aba039596cd1d58496135ad2b275d300a38b7d28e03764138758bb4637f00e96624ce3a7a73d23592a49cf56b5884d79d923c739beed6961f52946827c9b45b5923b5345ade6e4dba66f2c7323aa6526541dc37b830dd38b11f9d967538a226c3a022fee88bf1deb8b478dc5bd507b85b6cf19a6f85450c3df055662d8a550d90a6976e8f3f75bc796ae2c86652d470a02cdf5e694565009106413815b78fd80bb6e972c015c83b077859160f6c03957ac0d2d45603369978f1a0ad88bf6cf05141c81b84698af28ecdcf7c659aa545aa4a996411d7364bbe90811db867553d10b69bd
                  else
                    0x12cf2456d06cc7b5c19e6450a184e755874236f3e8ee95a91216cb89201b23383d9cf9e2a7127f567bb846df112582857beccf15101e389aae51cda50de22097af32a330eb7b3621067c7a2193021b3dc07e1d94c961468c094af210085f0b06823200aae04015c3c65397196b2ae9348a2b229218dbcc04d3a30eb81beab1af8f161544d6c3c6af2865b370809185091d10b22de14b16d28c658ce09928aad881326ac9300248647023a64c46049194afd41f0ea8a7ce65d3b8c2b5aaec63c19064cdf3728226948029f6d00c5c403ed1f1c4accc62f1744023a2599d7255da0f5eadacbd6b45b35d4016d172646c509998bc195a56cb9f618020abce5eb89ce6a19497ae0846197895f7cc0fb480fa64905e0ea3485968c9a0ab8b48acd6cc5e4e1139c4310bc3176ad0a1f342ab29b46aaa186d27a47a40515aa4914243001c9b6d9b212180b831ec4eba3851a334526422813c1df
                else
                  0x29f0892580bbb730f8926360583b7dfb1ac914a104a2f20522db44949cf99c05aaad6e9a5480870fcd2d120107f319bba681795704c705706423934982c40434d0c5c3e0d9b37e3ce0d3232414909dfb35400c7c046378c3140f6cc5704811afdf1ccd7833ac165c796dd400ee4883bb74a3322428329eb1f562625e3a62e5a482c29b101206fce59500dd22691ad766d7168a36011841cc0f0e8070126e8db0aa5c6146d7173f3ccc6265b162861ca57067cb979fa88cfd53b0903daef58273f45b97408b02130ae94ab8cc6c8a02ea805945b046854f845d253455d305378eae1ac7a8da0134056b23cf2d2c2e8633b70c15a440dded87cec98dac1991daa09ea8337c9337779d00af6e9cfa63db8a78bc09f0a151c96a141d3a77d00ba905406763ea1184ac328a70ccaf3010996ba69f8206b028dbc769386f052807329bc06f770048d7dab5331dbc694d601e870e234177af98
        else
          if b < 5 then
            if b < 2 then
              if b < 1 then
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0xc2781a97439b473da3864aadca3d7d7d30228a139d78b181e5c72cbe1de3503698dd16dc8a30d4abc76520fbf7d11ecd76eab32175d7d48c55c8740489ac07517527379a50a269aaa464665b883ab303b3e4a0b314c2267512317266ba4b8612911a184b87d6c181294a5d7a2188280090f983b782a568308d9b44c3142f590da3d193212c6a51f473598d572ccbd42b41cea80d6442660fde513ac3509766e0bc792a690cebc53044f308511c3a617a1c65a91b922d660045735ec7891232f150133b4765c4c2076db198014d3b4054b58e85c0db921d5b623a11cac4a0dd16221b87cdcb128efcca26c99db59c022ce221eeabc01de4704657291a7a92971818c50c25635335dd0810f639f8e716d49b69681248945816959c36162cd56c3d4d73058b9816d68979538d96571ac2138ddf8064992218645fa7162269318418096d357dc0236558270e8b2b2c84237335c5e1c51d5f
                    else
                      0x1ed025d4a3ad82163bbb4c61dcbf0a82d8c4463fc046b11813a4dc4ca4c2044d421a56b0688a61a4347e00fb8ab6ec5e06c00526956441b02a11a73801004a40db73a8069d0a9139c8ccce9b34d05130ae54b268c0930017ddc144a483c149684a7090a2a944008466f19ab9148d00bc329bd9d3c6512f5c4b61f1232d3688add34f2d0eaeb2eafb8c5e5a263678b74054953b747df56fdd0e40621c37a76cdb7eb9aa62cfa4b1aa3db8b74d230d0a92214bf4268b10540a80f31f39113aca47e702856ea20aa6eb21b590ca9db7b68b2d095c0c870f98c31e465bd60ce55bbf0224a3a11a41760ecdc3e4ae998ef01d70d323d636d0944972aba9943975d7c4662f78c4cd78760f928411bbc6c04f884cc194f7abac4e0e3e1ca809e5b06a2d6bfa4c88b0997ad3e5045937043e41c31017b9bc3dcb5276954a3aa918e15268cc2c7934a49788088a7218584f9c8191409ce7d3a2b4
                  else
                    if c < 3 then
                      0x5cdb3b2de1015452107987e3a77888b4d38ceb9a09321bb8c626c6735d523ab25ca5bedeebb4b12e4775367252a2910134a1791124670740823a20159e9ab67a2129e15a2e961af55a31c9836c75b024289d23b96eb421096c2c10ddd92954d99d1510e3a7d0d44e115970f99141b280297d81a98497313e10d977654e96ec1d859261d28360d31392600664f06441ed2a1d5b7a516063a1540072e60294d382421c8d353318309c4ca4f0cc5dd8408c7a36e191255d65abf802cdd79738b87871d2a461584c7981d3521eb5a9da8de038921860c79299b0a4a14d6069c78e6add9bd247513432865bc90730035c4d1096c991419ef13147e356d72b4edae46fd8d4044cd9f04d8990ae701874c118a64454f8eb93c33410940df7e95a9a493d8405e6801ebb046a5169c9472a75cbaa43675a145a5b646d83bd0d06fa696d5e128a47025702a148ab28f387ae68a34c15b8361416af
                    else
                      if c < 4 then
                        0xcdcbcaf555cf05643044578e38923e69184b6f857b5c1d3389d88b28fa02092685c5749112e697a90e6ee4b4f4158ab05e1ed3384e2ec93b127c1610e150331439a2a22649030d7a71365c5682590bb12e508bb4127b41062cd37e20f54151aea3a3101dc006e257be2a3083a85850505028030bad394541030829c358b62c1d52c35e58b09e04a028c2114c5cebc33147ce8b758bc3664d0a5cd025caac00962ef91388358b8856ea4837450e9d5f46088aa2de4c06240bd67158541ee14d794d4889a139d2aaf6921488ba8ba2ea20d7868d15d00eed0a801d2142d5e1b2b0bc23681813c78d44f5284f40d0b3264db3e5ecc36aad6029aad8968f562a498262977c8d495aa9284dac7eba598b6a4ebb60ca75a22aa30288ac9bd8070596e8a56bf7f035c0b475f648d7815b6dc1710bd9b93d16848af748422762a5c1045631701ac27972ad4086b13b8a15624999583cf6c48b3d
                      else
                        0x286aca039fce96e2a05b73c1538eb8a0bb4e27c2b9785348ac8c07087125a74a9bda2c82fdd64c495065318dd665e88a484ef39ae289d8b61a8a2708892558a06957d760b55d3dab43234fc88e3c9c482e831a741d60b2680e5b6f5c5806296abb691efd1a336cc4babc5050d222d268a86311a1e21c17001b104b52c3392da1c82beb0510ac64b404898dba3aabfc1828421462f2068ad94c940e92c8579d0f0cf873474fe1309f18f8c009e11a6338d15669ac3ab81704aad1508439383afbe2b053928c681577e29831796b64e81109014a320c07c7d86a219de84d8250c08a9d952cd99bb436699004d73914d302baafc54d44d29b97af0008054a68e96cd04f9b82f2342dd6892002c966540100583c35da8e6a9b7a667bf4462cd0a31d9c14610dacbece3cf4962304180cab58a5a104070ecae9516790933d3a94e7929a975d9aa5410701397ec8b23099d6aed11dc8f10e85
                else
                  if c < 7 then
                    if c < 6 then
                      0xd80bd51129c59e8ecdf42b679590de49e4d448ae9849e30032c7a0b8527856486cb31c9cc59043005b0630901980a5061982544b64d49956f9a2c9158c276d04553473088ab55d63058f118ea8b54c4aa1134436716b47e104550d4d284653db2f4ae872429003acae9af3d2b527178b48500177592c8d751b130c575bbc1011050f94ac84943b11e1e71a605edc2949171b27599d04abc4a63e024557a4e5c31ed013bba51517ac3180910dd1db9c509ba66063b24d2ae3863019cf5912b4e6b79e4eb8296433a75fd036c1ab8751d84a10860811411f8690a43de025c8608b101872d281914c4652c361ca2b634051d660e45b0f3255aa6650291d584d72082d114639b836158baf52ca048b85c133b62469e354ed892d39eca2a513dbb4011c158de448a54dfd87e7af81217d0825edd90f2eac0d5084eb349b08602208a8bb421454a20250562719e2f9966223626d2120b7d6b2
                    else
                      0x491107809ead186973f674ac01229a250904251da6ac0bc2b546ad049dee042b604758cd5263e696986e6ddac086460e62618c6a745e40ae3cad906c1da188de9c8a722eb25a381bc4b50e877ae924c4b3d55aa6262147124e10392cb1382bdc23bd5cbdf78217b5aa74c03b622c183e3e580a282d9b313ced81b7a9ab1b15e60a36aa8e5a39ab76b0eacc911933a901d21f196923a5e6629d42bdf543af939b2a756bb74b67d57439140970c72d3cca7173f5a1d3442474b8a49825ab6f0334a288afa6b0c8e20006470c12b990a6641720a54d8beae3858e36193c0866a5b6690b5927702b96e9dc40b187167ecda5817467b188c6b20aa2c5c9376d695467554718128cb4eac1b482eab869c69a3056c935223183108a46e4f8a6a8cd63588386110b304e200963af57119b42b997976b5f3b39ca540a03a37116680731a2b8a68a5a41582c2586a57494714a3a3c290a06d04b98
                  else
                    if c < 8 then
                      0x5acd4bed27a854114960af1a8409442cf006dc075b3c88ca649e8a387afbd76202db957b045822dea81416a970afd4ae909cb136f0c21705795af8ae672ba6ec1a71b144958f404c765497df6281d5a85224c63ac635e92d41aeaaf8fd3c15cd8c9e266de4ea9f26b61dddaa77a2020555e1da7221e01d6284c7c06e5e76ace3e0434c88247e7930c81e1c27228074b64a8d1c6ae5eb46f006af4e127085dc9e08dc4478088204bc87023a36989d17541c4af7c431bb35f88647d9352105dc382b9c9e10210ba84a8d2610bae2106bcc58b7722105544123422eb37ad3812226ed8af64505ca4f4e00530f9c3d60ad92d322deb3bc88d1c8e3c1c86a51395702d73b221a4a5b2ccdde236449d2c8af1c74b22bd0c3a7d39edc0b9937c2af6eb01cf8011c8a93352b22a4d1509f0e4355444f048a8e9ce8936d9738f548a8f0d3073b12d23974851c464cf105ae0ca1997654aaa95803
                    else
                      if c < 9 then
                        0x5235310f448422ac84b13746373f4efcc5e18ecf082540c4d6492e474ea1a70057486519c344d3a318b8e1710383e817864edd822d5a87b285b9a8554d8b5318386c0796cf4b35e22008e7458d598478264a02766c654c0096d97956b8b3565222aa91e99331162f7f02dd8620aa838cbecc0443824980640c758b27878882d073a8254a117aa4b177d92baf2973dc0291a1368639b685e2ad7b5e916b915087ad16b095c0c71f0c8ad52380070c920d7335b152aa6f554a79b22e896956b9a45040bcb8d13c9915ccbd0c3132253069987cba11252ba346baa295830da2a6c01aed28c05d155e45b573c857d11d106a56a8d1ca643c6c752dc74348821d1b90099484b47b38500e1226c56dc5ad97d604acba298548bd72c4e3c3c7ef23a36ce356b00a95be35d5db1722ce70216d19838250736941d912efa12220a5656284c857387007d0472fbcf68ae491681f545450f02f00b3
                      else
                        0x132acd50710090d5a83c389e8995b644d344467319b50c575ae8bd24892c5358c1e303f240a678766c2bd302bb633c74ebeaa030ac0e4de383d80c10dad11711e1826032c1f5d3e82ca109ea2ac20e0ea910738a0885a36aca89cc0f988612706e082c84de49789868010988a505e3a512833ab872d916a207ce4c1d94a0c280390806bd6115964c4e7919f0229e1d2959e82005d3dc01251048b42ba19acadc22ae17566540157196a7113d1671bb0dd2d98e888828b1100f73792bc06e09b21702424660a01a90dd7c7070c15462eac027e2a12612d8d0c096c75e257ed116c5441524ce0bd12f4f8904b84cf02841338aa665e264da8a32b0d8d66454b34614e479f1e0ad304994b864a2a0a7107956566d143c166055c7a5cfb1383b24ca87598e2d1d438ec88d448c30c84b60ce8d085b20a2d8271aa9faa074a35793652a772d0822a2e201a40e191c14e9ed5028de872c9d8c0
              else
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x1212b35e4dbbb89014c911492a5841af8bb861abc472ea3fb08925196faca585722c65400e3aab294373b25b369c9dbd5ba8abad4d19284b048b914f121604e80fdc4c4aa51987cf8b7746350ac2549e6272ac862920472a5aa06a6e1d5698ea0d066324107a159908573039aafd85e6aa00ae102185ea4991b05d78747107902e1cca5055a4e7944b41c1528a11b93555480b07c8414ae65d67e5c52f034a53a8af1d8e1309f3f541d85a0b606d55348e1c4485126ac90e38162efd03ced1d74c620601645d8112b8b4ca576d009ee9fb8223abd82d7e3b8851cb2bbb78960b435a9a745eedba8deb5b663045fb67dbbd20f9642160e00544e2ac9229cfbf829a1cb26789852c16b920ada2c22a2909184ee7ab473275d525a8a2645dfa1a97e9a73ecc18fb272adf47597c334bd15b4c9910ebaa11463831a0b1ed8497a714d14bea91cb76764b04768d398b59ab9334dc03a29abd1
                    else
                      0x1221c23f7e7ba7914449634e5905ad014da0f81124834ed8bab43bf528dce09624113c11a502ab723c7700d19b2f35b00168962c962dad0ad08741840110208063bfb85c8b83724a40a6c0f803ce441f94c22cd18ec7d27eca92c59720ab9ec603111155342ed1cb610a0901822629e0565f140b58bcca12e88aa0d52b383326018aee62512a83ce1316c3d5cc0cc3ab313ae68ec3417a351859ea93b57acd54f60ccbaba2dd4120e4df1e36f5319555d3d355747d910617459f7119b2909f293934ead66cb04e431eb2cb8faa200ade2911d667d6931858ba74a5216f20140b23a95c730462dbf3202328728d122f010fa262b9c87605520525c4b316cebc7e5274e233c41b4c1015e9238a1e2ed2ca8a30e78fb0d583bb07d84e0b66ad6ba72a180a46c57ae39b8ca70594baf6ceda3026097272accb14519373d4cfb98056d4c34303a4031a2b9130042e235ae20661885c1f18349
                  else
                    if c < 3 then
                      0xac91484ae5104e44cdfa75cc25044c102332252e7e8143958ee73f90d8a461f8191a5e0d098201978854996076ac90533ed6e0b1044bc38d221907a1da12394a4e0ba0e68e754a00abefda831d2de3a66be38b2c314db064a93332a5722354b05f7cd9d93543d4d83486e8c7965b344b385412f747d46d1b018081e011c071883a0092431810d904a9e78518c998b3f5d3ca9b2101d26fac54044011b125e5ae170ed409b5459c046c2a76a728007905851b06425294e64dc164a2bcb0c82c5924cfc8672aec98ef59268b16ce0973cd9b0430f05b70e23cb6fe24ca0a9a19594042b502da3c4cd12cb0a2e3297130a0d2400f809e6c8557050f461ced2ab3b1925258084b247112cc3b4d15f1d58c34675edc140981b93ae508f06b119154e8800148dec2aa667cabd3e58b7a449a7c0ed71820383a392418510b05c57554e7a098e8dc368692d4bc5a58f7e25313408ac0050eeda5
                    else
                      0x1252cbbeacca13c38d2898ae88b6900db108daa372f197d0295edb29e4495c94f87364010fca2e10243042903b7c695ba7a2e7af5770d321912941225640b2136fb345746352ee4e924d38cb99d7609f608d9023261530481cc3320008847ef4f60353480f4a365af1f04c170050514553d52c6cd650f3af8d43610e22780923003af6508a624042ae113337442a9aaea8fcd4af8792046ee431d546356f213939e4e4486c9cdbf932183c78881db9c394d457726204920ed300990dd5d0013a4928c1e0a79a815b186bd42c5f9e115d8c79e8eeb862f5acec1704811d520dd6c06c2b567c5a764b9b91876272eb50991a3738abf6331bcf109c20516dccdeb542a1e68eef16757a7400c369462b2c9c3691273b46864d150152a01108880a6995838412cd65160b543d4950610302bba9802bb796183864bd6a3ac9d32490c515312f90060ea4105570ee21142d43f8579a9f9ea8ad9
                else
                  if c < 6 then
                    if c < 5 then
                      0x165827b912d5796b14c36c8d35faa3d3b83a810c1c059904461805abb2d43974a689d5ae09584162e369e36a09c10a2907e46f407a8d42806e4a11597003b4062dcc80bde42760a7a62a599a00cedfafb2526ae8646e30887e11f86f5b31562d2cd2a9c32cb48898a7a1ec416b31b1929596d54946f1d26acc11aaed1af971d48daf2142f39810088aa53549c0cb3f4a646ac220a64374052470aa585c0098f0e032929174168d86d1ef05669a1a68660946576e4db80f228598f58d73a3e7ab7d3233d561091d9d7135ca2cdabd9b54146ac70aa384960d9101da11826aca382dd65e8c913c89c2e90a54d92ab977c356186aecf08295b466d4dd1a9663d193542c1420d84aa43c0858b553812ab26199cd0a339370d46620653790fc75228b14198b21093482462f9f049cd3f626a15ad8a54b70d2085c11989c17a3900d150065921a8e904cd8a5afc21064c46c8702c62e05251a6
                    else
                      0x169908044c0d87ae9dc20c0405818281201b52680493c91e0f2cd275c21c02ad55e9456b0c54026d3d76eee45e2a85b4340f6b05700d0943d2671f24ad14630958d2214af39041879eab60bc9ab7aeb7642cf1d433645f366d34b0d2578a22e991eb11a3b8230471cac9e88544f6c924231412527b02ebcaa6b12a7138f4f1d0a0ba6a55c0a11bbb21152bf4d3d1262a55c3030d1d87a770db2b672c535f2e983aee545a507c3b36a305bb9cd1a93b13030cb951722b4427258b61e4c775842224a7044200a12a5446daf8894e35ad2e9b67540d4e405dbb83a6df9ca28e1939a19b0337750948d41aca70f419098a2b1b02b1387488cb5d2ace45914b65ba3931d04377911e1aadb35beca9a36d5d729ae868127a71a91128e7b52b7258d787e4035445135c0f674d537550e350533ab675d9d470a92f70ead1392994d506bebb752160386610e91805f02d0295e0d7966b052eddbbc
                  else
                    if c < 7 then
                      0x12e960a2f1b3b2cb45937409fae6650f0c582679cb0da5aba06513b5b38417a6eca438566ab388f4fc53c060a986fdccf137e528306562cb0fd2a434008bc12e1dae54787ac9c99c474c3ec2a1a549b83ea97db2216e8d7ad5a9c5628dc43d12047b6d8fa836e9b0f01609525b146a70c723569a023a12155f512b243cf074230b3b640b102f5213641d317ad518a232b1a2b043a9421506a0352e810585014402239c609e3d3a1236c8aa04e9813a89c44420bad0770760245686a0d12ccf8552f2dbb522176076c63d71c0c7b826ca010835d9b66f78cda270adb58c069aca02a95f2a549844f5e3976ac4f87217695f14806547d7c38908243d59401cce789d70daae1f9662a29603c820240e7684aa01e45636b1aab84110debf6dfb40723024a524885b14660672d22961620fdc5add30d88e47b3964c51ea75c1d022f490a0179aca0404632ab08ec02c3a5280cae886733668e
                    else
                      if c < 8 then
                        0xda79eb60b6a0447dea7818bcb01610b7c19f203eb9f8d6c7d8ad08dc34c56a9883aefd6a27670ba400ba78b5232414501a20766e0f451664f434686cbd767601b64e565bb6389095b36a29077f04d652460242cd4cb50042067853032a0a08ac3251d4533720361cfddc3b18035f06dd1bb5771117593a0396efd9a80c31613453dfdf94e6e2e226510b388eb4c3ed818318196a47852a8d8c45a9dc001d0d2a58b207ad87a55ab705da91888554f45c8af4c657a31e0d10b5675d327a6336c5051080e52ba130cf165f2d4d17a7d4a8380ca3983764527c3ed4f3d22e3f962803b2c9d698652a49e50faba2585e7501a4ee483116f804eb531a4844a03033219b28d2b824a513923a6ed17acf5a98163892998602af90da50820b92b52ad89d7a36d99b2b0514565003b330365c13042c500e4e187a000d2d3458500480702b7165d4602553dc501cb0b1228a9e9a03000a918733
                      else
                        0x1014b780cc0da1904e5ab8dab040b7e9325aa11d33f72bde07705c36c1ca044525dc42764fa39d4ef8d3945a1868be8bca625fb1660cfa0b0360307a70f303b7dc927a2d9460d6c040a67deb3a46dc2b8cad7312b0d8405ef2a3c6780b3660c2d96782c88b2581551b8e274a08ec94c72429a0a6495b74544217b4797bf5ef6434669cbd34042c106280dc721554964c9e6608969d3c9016b111ac299274716aa8b119c2670e2c59a2c5150431096433deb35621438405962a06d90967ee839b26dc708a6d0b3b9a80b3f3a92ecc9522f546a72b3e45049be669a63d16de3dd60b4cac8c1054c937cbd232a585da22cfc7588e22b1a0a5125f32caa0128492304d7237cb00b256dd50d9c4e485a09e5d25b3543892f9cd72900e519e88fd53160184067063aaf315a9829078d3d795a4116a78dbaca185a8dda36ad71fc14e699d69c78ea00a22028311cbcc9854e882862bbe44a1406
            else
              if b < 3 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xace436898cc506d65db72ed8a02d7ae867e5814e94962270630e4652c8dbe857ac55611ef034a206b99260c564832e166510ebf94e8c83087dc235eb49df9c4263a72b523ac041dad9f6260e275c4c47e30bbf2049eb16571f81395ea8d86c5f1f6cd5b0a0709347721ead75769ad21ab1a81bc3ab2e071c806857494486a01b42ef928878964144d38ad913783bb20f2d807738cd07761a88af56aa912e4511480da802261cc421344aa9256a047af53606866c52588c8159aaad847c1a45d3f481805159a59208428d2111e8c5e5c4019a81d163310e01991053f02ad729725814e6546f0077697490054f15797015580143b07d75a9476d9c0e983da4f74d8e326404b8d12d16c746f5a4a4ef8b10160008b16fd4a58f245542e248425b65b41988e7a0b8157bc6254c037289204321c89f74ca611862abbbab05fa9520874836eabd28288fbe4f12894aad46516b7c0df8a9ce9a
                    else
                      0x3ab81356c5523e2ea3a5a75f8abb05a122e1c39ca702208411540e775512ab896ca1793da208339e5a3d19390384e9573924014be6c5858ec58b558a92002b48eb8acf850ab020f3ca31d8b416fcdcfb93d3acab75a96122a50f0af92102708bac6c7e32d2eb91b8428c3b747610bd34880d8369eadb84463d74d0a280945c4432321e263e741c3471000748f85d286666a70ef01183f18c374a3df2849513af015db389b0d56028a6fb40552d273e2c4028b05a8e67383bd36dab4c05481528b2ab2450540dc651610a38ec0004499a9637205488d69d8ba511f192c1d1deb33a9430add6a860aca86aa740ab2b28a3e929c224a07ad409aac6085c8ef991162b129304c9174ee42eaccd60f6ef50df90f4e0c4d7263d50224dc167d4b15ccdf349d396220e12dbf3236bdc32c0438307d6b4b23a584a47d9283772b5f056d1af53307d58eb889d0810e0271803d204aa73e4691031
                  else
                    if c < 3 then
                      0x70300846870002953314c1ea22554e83147499c27cee83a3c005d72f4e3159c0d621731c9286f22fba5544e0fb681a217e4894942a0254a25e84b0c006ce0381f5dab7e1890491f9388b13a4754ece044faebf856a15e2b743377e7a7d792fd34662fe15faa3e7c72294a99682660806b45322d45f02ae1d558852190ba4e27bca88c1373b366235f06d84a50413724911097b60e5eb7054185665a8411144c06074d801440b466aa86398f3af8f876e13d536c8213a8d81e0ef0f4f636c70b6a65f0a243c0d27002d5fa8ea9926c7af1db920c02b538e1c3d3c4052a722050e0ee4a3e350261d705414aa58b03754401bcb8d3413129a5b6b2eba1d1a6943a6d28d1eede1ca508ab1285a7c24c917ddb3285cc3a9ee126c9c0bc22b955c1a26c3a72fde072a964c51cea39ea88daa94e10d098ae49d7527ed42b026b9637787afb14666008b6c95447e08f4419bdebcaabde44e9c2f
                    else
                      0xd2d838c7a2a18940c031f5533291462de792a737956da901d7cc11074a4031294d114ca25c85d054ba4a2aa3962a601556e588a7974615be5cbd91916ac91126a0a8635bae42fa2cc1961c2676a8e2514d273824f461f17322a79122d1b772e83a8b4a6af971515ba346344b340ecf520e7be96e5fcb515e8d718d48a932da2083c2eecb390aa33af680d72c79c13ad684341f59b83b0e4e5a50f8f8a96e401f74d05482b6d321896ed08ae3d346703211ebb82341a821d023a6702a5f5aa032f1679f35258e02addb91b05983e4c5989d79499bd908853a5012fc57496219796ad4abd365b8008d0df570664c3f517d25c5081980ca11e28e42249a958d7aa7eb058d580434244521953ae06bead3d7b235a5288ccc03a8d52317e0918409304081cc0b375f614914568226057081804f86b64369791aab0fd80a792926d345e01c30c0b454af03043e843032e80e696869b76e882e
                else
                  if c < 6 then
                    if c < 5 then
                      0x112f3a245ce9a88069205accc9f8641c0aaf2cc0ebf7ddb04ce9337ba9ac5107744ce3579ed912ad504280d28b6732a98aae083776a6191b0d90bc167ac4d402ee2e9f3889ea659f5ba118fcd273005174d583d8a80e9324aa10e8754bd5540e2bc852178346cac3274a87b320b049d7c75382b6d0da7b4a6c394655b4742414b0b2dc1455aa251c412229f86465ba046ab0652ca635b406e439e388a737382d18a045162149d1e2d1873e3f562a69c068ce7ccc18eb762a4052019c91f7ef602e5274c6cf902c0d2e85c160d1ad9b570595f486c57cd54db4c804552cac9604ad24574088955b2febcc21255835cd2a1b028cb05661da94042931590c023f913a98c864db9b1f0ec07bad704802999aab7115dd2096627a23d21c926a9000f08f130731d18a4a069b8548f84800039f80140179520e5927115451851546321000bbeb6d00746833fa920c374852eb8291135f37195b9
                    else
                      0x411081ebd091600e2287b064ce3e29e8d4294929581451c022c3939129f603a526334d72dc93f552b56c59d04bc5293ea4bc7515955f13b51e9b706f4a161085f5e32f27270e65a848c517aaa754fd33780f4c73259b99552c2b30c5723954aa3e430a81988f1a1f681a58666e85e08d3405688e429cac8e8ac0f628b06d616581ec0d13720138302cc25f32c475fa6029be635a8c94cc09ab7690e4b328880e36843a56ef8fa2a0d67881655f972cbdf1d3ace32e30c1b3f301a78740e49aa84ea2a4487a44202c26c6089decd4851e3f3c94dacb6990124162490bcdd943003a3869019b21b89c68925340beb131f385e3e989051daa5a63e99fa4c0a5237185c642edc2c5171216ab762c2867e7201a0a3821656f88149e58d3f329d2a4819d5296a9bc9c79d166a50d570eadb9872110c6a0b064791397425d5839c16347892ed8f8d7f71a4eb96475b952eb195676f95b82d3a8
                  else
                    if c < 7 then
                      0x769df7aeefdf36288c87a4c63806f8e169941d41aa29a213b7d79b08ec055085dc455f420cd1c79c489d721a378ec1b91a91eb356bdf4c1706a209f0ec0252900c104d01a748dca3302430584abce15ba6ea0834922979c9ced6835eb24a084a804c429011ef500bb94491d20bc501522ed48b934d319c7de2836b55884ed4dc241127427d012c89034b5804a83923626993806858b963cf2d827d00a50f88d1260ab249d48c5977514d18e4da8eb6b9ab00228ca4182c7562065d9dbee8e11084c88968125cd0895bd0829d1069380a5b388668e18f2883ad581c614c62049a0ea9b5635a013cf245b1855a47749558a045880e3502f2e52c1cbe2909192b27a11f78c951a16a629d08063484d5a14c6615e2053366c38171cb4a07ddcd5d49281bb76c3680a63c837618d3b8f92521299f13386c13372625a2b32a4042b6af32486c7cd9561e8c4896e574f5a24fb4440a35b24e3d
                    else
                      0xf97acb7745dd6f806b0a30d31f833a458ac32f3178188044d45818281d84b730da31171441898294bf0551f21665651038688012ac4e2a7f5e11d3961da34f01f28b00902e3e9a306551d95a92d4fd19b72a124181b4b7e362b93b2eb364821ec29ec96c809815b78eede8e464edae4b61d0d50d41396181684655db4baa008d934a06d84e25e43602c54ab034faca0256262d087a4a8ce4229c5c38e8e040942f16b308e5048c290e32e8ca23b28eeea277641a4b51562c6077222466f4e269168da3b300140bb8195b7d2d52bb6000c73d123418b1dab00d2e598b048c5d3f56acb4a3d9a942c00b8267de474ea85264522dbe753223c3af62cd69014d839549dd64894550cfe0608ebe52f797d55b831e8d4835a197814ad2d14486cd7c009ceb4f4fbe727251746c221e36490baa70a228b0a1c44365a8c14d2a1ad86a212735765dd660ae0c82d8ab732d4126a04a7848ce0020
              else
                if b < 4 then
                  if c < 3 then
                    if c < 1 then
                      0x7d7acc0c594014de9b0b6c9f025a32f28946e31f016228d6c8299fbf2969424288bdb8d570018c46b71318d0b681984d7ef472a1b804259f7e25c90185b3689563db4d5708b071d5b0891e19127249d5cd5850be54f3a133ee94a2348109ca89335a9654992491b9637aeb1160653e86aee33325703b711a7a0b2f6740a85501830e4a2936eafb960856418e052d51f7e3caa3325bb46aae597c2ed1740ee35db539e574b805ce42c830270aa1bc32463c8a97879a16496216a1aa8e6232c862054a411b54037b6c652490a2f9492061ca384cc4b4ea51d45259235a4c4f9f3ac174d06c159260806496c3a2047c158ab74d57dc16342bdb6e9d33595ec4944e41082142d4e36597c970dafafb11b005b0454ab7a3d2a52550a1ba816a3d6d594af3c44ad02814e0e0c4130c10d1743a6b82125c49624860db4b8b42eaa0074291461da387f04ea38eec09d9d1d43792be09b78de22e
                    else
                      if c < 2 then
                        0x681bd59454006859fc684c9b2e5b35746532d53c18fda17789e1924adc8868d822191d3e0dfc16c9da881c555bd59cdc2eb065a5709d860b6af13874a31d984623a8860f3b3e9c09863392bb2f647af3448a4216f57c7b548303ac651d40c1ed1d188d0164e51d0604083141b1e0b2725979c8a0dd0404ac415113d92b42a2c8c640e3dc82d9c9f3f059039c1a0bc676ec184acc9b9a70a8a20536e4b3f5cdb3ae9030ebefe3af0b55210056899182799317c452a7a3608d92eea9a29f6eb9367700a9bd6c5dc473801e6446f037d4c58128d974223517333c8dcbc9e94f0a266c9a79126d32562f00d17245aa17766222e010306411c9a65558b51c7ee3fa2253d5270571c5e78236bd0685f988cd572c0ab837b5460d18f823d7a821386685b2f5d683545d2a5195459fd78ecc68d76c8dd23d489a4b67d3dd1c2924058c42500528ba69a85ad5b8369aea6d283c0780a942a59d0a
                      else
                        0xd093a368e793702aed87e05a54a4720a54a3642e99388513f6a1be3e42be080c1f3b82289b20a551ce80de9c2210ea994b58e9a3128d4e7f287c3b03545a9a4c21cb60cb811cd0d9d8a804d54c711bd0c524973a157bf0e7a8df601c8839836749bc04d243ce9f169c66f3b825a50c52fc34a6b080a9900634870b423e44d6919960110e1b06ac58249544520d7138619a2b5c09b26bb52b475010993113e5c97d4c98d04e03c578ecd243a142817e06d14ae7d7344e69d444c19b0816ced82542d2be4b423120b0cd2d2a40581813e62c78122c180e1e517c99183093e2d61c657529e0dd1a67286ba788861306ea0481d10e139a8981d0cc52282cb1f83394a69dbede5a9003043f923b02786d5cbc75053529ea034944323466232235765208a3d3ccb20b7abd5733e28534bdd5f6641a405538d8d940e9b96d559b03d1a94e3d4d65e2b318d01770500a4111a6ae065bab6b604b
                  else
                    if c < 5 then
                      if c < 4 then
                        0x1156a83099e1642c054576ce50b8b66f0d3e8efac1528c427ec05012b02e2d5a5dd9f9d7ab01b4ae20c7a0a138896481912d1b0ea21803508246bd097081fa0ac6853aeebbc5205398c1687d8486563d957cc3b4580ade3b404400565ca5b495c073168ba7c08ed81bd429401d23038b33175734284158e74c2d728419ca4f46bb76c4aa29d193aa647b006729df4136b583676285bc766cdd80251ede4579c2d123ccc67f3260b7e21f06b44dd2f3658adb4ea09236ca6b5b1ca439786f66a44a2934014b0ea3996292e6801606393c43076c164d2c11235053e00e75566d4931aba6a0f871b6a1c2850e56c19a2caa995c0c3a2a5443db044ab1e730e7331ecaa5d766259b01729129ef89ca92394a82d660b2495ceca6f491571522f236f0e5bf0b7119570e58399d26a36869249b2ae9b0220c26099716518915a6d18e04aa875418ab64e574c1b4e0bb90a53c1a946c22627e95d
                      else
                        0x497c85b352cd1085bc01040c9c163644c1a69e2fb636ca098a97b966d88249816db58cac2c84d1e70a6c640d48b79387b96e719a0bce474a40dd18d1e796280afd59cb22118c0561a756294e5ae0bd4586d0201f312930840fbe42f8288375d14bac5268ba446948a6b08abb03c6d27a8de140131eb9353b0256ac232a460811c96842b6387572480e99a38c453bd5cb91ce3ab82876f1140c16d2c4f38b9c55b5607c086849b8bf72f3db95c63268719cc484a43313506af2982a0f645c5cd0ed4c24ae8865d84adfdf263db44237428e8070d30a16eede874a218b83aa87b0e63336ce61b9af1e617a335654b2f6b884c41ad6b1447d99834f9bb31e12812cae8597091b95904a1e8ef9a50be38950ad1a1343c6084a6cb933a62200a834e6657232d51226922ba053a64f7f5a8d92368fd25a058091152fd46544e4358c90b3ae20f80b44ce555b726daa209f9f506a82c6b0f01e
                    else
                      if c < 6 then
                        0xb5424b95a847157a750606ab84128d22116cd08120e90ad4682cd6bd6e4033cc0ba418a0f859d184b25c72a1ab4b5a9b14d4db8a76105a2f125282575b9c76dad005b800c5a910b863e3ae59a6c112bb439fb59770cc53b267c80512eb67542e0c78ce1b5b6ce889a0a53803ec000c9e3a68b58fc7b334aab81248a42a28b9e5764c6f9f16063974a9e95b1114fda0f4d3d7661e2375582f92121649072ca5a9945c347075672d30bc5a1aab89a26ea135f742052d79282c1aac942b88b1ac92472f4b4732896001453eb6387b68418b42493a11e1d11b21071e54e0b364ae2ad173f8679b51beae2be76bd25a76003d810b5dc1581916002306c4385242f193848d2b5422144a49b75ca610a1471c88004dc3cc10e6859a46f0c0025faa82e2ec82e8433632628a8136c4de090972e64e4b3facc53ce42e99d9a9341d544edb0352b65db7ec1c384458f082b5c2d89ac91574ef66c6
                      else
                        0x21a2f6b7c820215e0884e281b1665895b120704a2c8ada87775a5e8698bb87a39d8fab2063f514ac006f2140f18c0433640579822e96bfb20105f8e015495229ccb1b0080502121ba571969b6b0575a1329db24e064193b497379456bac5839f2c0d128559a8929f2a4a0230a58297a12a3107d1c10a6a8e75c477da37776970f7134d4c9ce95bb42170118e28853b764457a65c41a8b6d5d000f29d60cbdc56bce9bce048e0237769eab40462251e295dd8946d077855fb8a0dcd165338742bd34bb40688ba355311b90d7ce23acd4d18b0b48137419e0b614ec0e9e340d12ced6c73c3cf211151de0ae6c3a99406b0fa6262a866cc0133a41796a739fc07256ad7ac44a3e00f5c165af58507e6671b160819e03427520ee25cc5e6634922d54df12367b33869894190d3b9b006cb4163d3352a753222e8071e9b700d62d4d80a38f271778c2b53657b058388b00646cc3d2a8881bf
                else
                  if c < 3 then
                    if c < 1 then
                      0xf8b202ec5a97672459f46d4dad72c665595408a354a95daad1c3893e2c33e477403d8060c23b40c8bab8d85a09940c1d9c5e8dc2931a939b6ebd3b35ebcab14a98a745988942b943b7459e1db4e06b18b6942b3e0515cb81dc8934ccf4abc5d98d288853a1a58d96a58144c70525cdaaa2f9a056874180a6a301b2a09d411c80d6b54b937c491892b309e0bb628c7a4868dbba927069efe017a81e8098ace74a4a62084be8456077109c67511e0f530ecdbbb623bb30b5b0c9c1408f7ce1aca6d215964169648966d93e92443b990c22ae63690cb8c206da1a515b680b9e26bf1acbc6d4a8a35262c1e96e8c279c9d008a9081df7066833b8e0a8375527c94208c577e707c00491d487d1ccd80412709135d3d6bae4a06a73502e22fc85f18304424e1d419bcb2a10104c0ba00b92214902ace4156bb21f581520288cac0d463bc95695d726899a1145428e74186c9383ab01081ed07
                    else
                      if c < 2 then
                        0x285032e49f1b422805baa710802765b0f0cd23ae665f0546f694bd447a34dab0239a222969d8001b3a5880c0d6c8481f72792d9636efcf060e8b2240892c7c9a6a39052b5704121b40e28d0111098045c8ad566a00283141991196b0a5c31400816ebe9da94653ba7535c5da35a41e28e2f411f2d75a13694032cf1a10bf189d85f6868c5a8c5a708ae526633a62c42faeda19382d1b10ab8cb85ac1168da5df0426f60903938e1296ae0160082d6961a534515b0b84da8d22d3551656ac42984c975c04d43c6269509bb68ccc4b2227d5122e3bfac087ad1ca2eb36a7639e72fc30baf18cc39b494547300d567824856196cb8e3e568997ca62d486b97a26c5ddda918154e955c80d0524696475b00c114df841cb85e084360ca29707e04c70b2428bf027b4e0e857a3de0b1735dd59745f220c48ed5047a05e39512193a35722222ef3776063c0a269cd14ae69b2643a895031c784
                      else
                        0x11122da12505f1cc81a47082d9279696393d4984daef5fa14b6aab9597e5598a38651380239d36d5bc718483246d80f3852c400726025b89ab51451b0ce42beea748a102d26744ce4d51701dc780c01326b88903d64f8b2f0d3a84f28d5e4cb90521499d856088d1f0c604062efe0cfc16dd023342aad402e8235472a2c7b449a93b696805c1802f68346117755f841c191990d45a86b0f5ab67edc8dc288e9c74c50acf4cc91183ca5adb1eceea2681e637a6754399c616df5444fb4189ca1b3e09bb4622ed92576c3b03e6e8c1b8b5ad08e39a8420fd7191d02b988479b9586d8954a80ef167e5ef4c90cdba8442a5aa7f78da06edd72f0a5a4dbaf692605ed6fcb981d1dc8b29952641469398c9aa79a4509f6ce4bbe746880e30d9240437518178b9e3e540ded36f2ab83a8dc024288953a3e997af82adab438d2ba500164c208681da7c953202b706db7e86cd720712b5b6c9c13
                  else
                    if c < 4 then
                      0x11d919a85e058616d6c536e9fa664540d5bc659ad5c71906809eb287ee3027767470ababa9bc74d4027b7064bfaeee12e24c5a227b34846a046f43674ae4920de2535e02f393b6691810c441d1060d1a253d63172221a92a2cecd4ce1a4c46729d5486b04e58e14284d79d052e2efab86ba68aa86ef8f98cc4434ae57a3147918e8620cac3912c479d39a45b8c2a9908d512575819227c006b4b75801d949c7c81e8d8590518a4135316a8427d0d38ef0b845c28b03ad1540e0d32109580e0a21f66404582d3412446b553ac504b28c45956e2899da84855f64de4210d393b75c92ea15762d1a9a65893b4b1c46bc4db9754aa10bb57141b5e2122618741546f7e5333cc7034368448018a67ce835043a7a3805806ee1dd0eb5bb58611a30acb4dcc6b5dcc192a65582aeaccb288008b40d0d8e152129c44dcfce95019119d1e01670164df2121c22980460a4b50a516f204d63eb2627
                    else
                      if c < 5 then
                        0x188df4504add4245a406a4083c94a821ab70dd81b8d9f099b6e7cc4aa909780ed9c60e340839e45c916d6584f79703899b42142809d1b3c0da6cca44a63cb854ec57838abf026060d0508f99027265753626df951ebda857c5972958835aa008d2aafaa446670c2578d19cd4b660497f12ec4020633a884cbd134f05531f4da48a314721580d4aa34718557f00029b0a2d47b71cc933496e37134cf4f335d8b4bf6cacf8ada5182d309ba2a8c63d42ee5b02c8de255434cc836758af981e08ba74d711c09695a368aa596c617889a6ca269adab9dad76490673adc25726236acaa4ca0d14c598274aa7292af4e727e85f747c0c93f79da35d16c441a19b037164a2dbaee76075459cf37088db7d0c52e74380bb24c30542148e55228511b285a4c45021cd73c745cb29390254e4c5aa8ab26ae3a5c5495f693d3a8c03bf0402e22576c31d132458c7b35583020421b06b13b702e04cd
                      else
                        0x139bd53d407161cb6133b46e50aa661d5e7c981854502fca963e737895afd2825c92d487125dc00d73e7022e8f28b69963b22e19c175d31052e9d44a902a74c91dd6104d434285a79d161825e1601b2f76460553280431513e33386d498162355db40c535c1c22bb920122b822d1e4e26ce4d17c110a032a555a8749c43b8a82aaae1022b157cd3e74ed71a672e7d9a93a68818ec20823611b8085a7d94f6d10f02d2fc1926988c83658cf2e298b1bb4e03d269cf84747f0144210c3c0314e1574aa79170704d5aa79102076ad2a04bc1c336dc740148504ea0d208282f90ae31241a522683446c49c0cb65aea7169951d816cc2fac482230549c2d3360fc25490fae67165bd40b22a1bc3af3e22c64196b3d71a22b2aba523214044f16e0446c1521244c3134f2d1338ec80fad28ab230c8faf4745f16af28bb1457e00f211ed093e68f81c15ebab2269b46b1081320f62805331a94b
          else
            if b < 7 then
              if b < 6 then
                if c < 2 then
                  if c < 1 then
                    0x16c599005ddaf8966f9c73527b69871784163c240bedc84b3f5d61d2c509c568b1080616211e452aed17b2cf95671d64f220dbcf28749807f048487a2a435703cf9954585b9a638006526d0979e58f9818e5a60152e060642198b44ea64c3939398ae45aac5033047376d5c682e96958d4ae2282ea8594e38d4f34bd8556c96539510ad424a1af293ade7baba804b4b8149094e3dc3978bd614bb54b802c51412a852f5b540194834726393342dc592e544da4381bea2aa1be40748e08e6273930dd6ac9e72add926eec4a0ec00926e83160a780240080d0378005510c86fcd3f595092e7875c1f72536953cc27153d50c71743d0669c15d0cacfc7b0c13ab0651f0c817491392ee03696fc7b21cc5988873d65685812a1a63230e3f51454001d4448712f107af90aa1af18a814760c7197e33e735ef920f42f504906a4964a2c226b559bd2c61529b8644525b2ae3e369d63b5c51eb5
                  else
                    0x39e342081b4d81027c10d3608f1ef5e996d799395a8603a837e721506998ab8d924d1320d80c034822715620700d474991801209a457230259c8377413a151053025a80d4f6838c551cacecd9e26da3015cd146030432960ae8978b4439af16e3e763864a3f4035564a2e0c3156d10bcd14ab2032aafb0347c80ab1e38067aecf410685b03368b0121a0470875a150b6c9822059d2bac79ad90016b344a1e39132e4e8d43104b810c6bdd3d69c8452aa99175553882d752096514eda1cce50a683d3d0b949fbf5231a85217623f4b205032d085b640507a37cc22102e8441ebc600914ab53053ea9e94915de260cb88a5a6857486046c08583089622b105c96a8c984b0b02ea82a51596be20d50e27848082f1db2ad08f98a0f109d2243796e285c99202ae9a598d818aa69516caf4743299ae0c997debc69b14646a285167511c00c15cbb024957bcb6ab0b579c966e900ae140cd8d
                else
                  if c < 3 then
                    0xd634518eda307c5969eb1054de8b5dd195a81c5586e088db301c94016c907963d08f28d8046390d6db10d99081cb9f968686e5f8d6dc04037e63baeda48e2c562374cec8aaa21a9d20a41e8368cc6adad643dcb628d3a11404ad52291ca6b810ac9492f470c72e995448cd6b1444460d0014578c1cc82f38ac803203ce895c69150993100205c260cb491bb0b5e3060f04833c464d97a28a2d7e8c424605ee4e6f46412bd0060a16fe8a37d7c43e694e410526cd3bb7106a3485803d357080969548498cb5e92a6c8e0b80f5d2d274c419510412d4e35ab9010cf9204b489f20797a98c7c52338020b10511edb4ef00b065092bcb3122438691744055630b6d62cb8240dc929b11699347da198264ac79a20f91368a1318451c01202a42ea4ac7342110a98108e296b42968c0d41925c148e570afcc4d0b5453e287262c187a3cda17e0a41e8d986140e61995341977b7a6a58d1d013
                  else
                    if c < 4 then
                      0xae24c0eb2c0f4058088620eb80596af81a629e4b0935db05f6271cb2b9ad4816c9af677454c2136ea13a6c1bb346ab395331800446865553540c4463d8cb54fe6417ec5f2ba83aec686d644a88b955b2d7c74e9a96c34a40051b5a8051710d0886a2267335b785225e0d440ae481228d1615966dda226cd434a4751449a8bee86b88898e0d59f150f49c17071d4078835f126c56f0b2eb4550821903e4891b3b1d74d302e81628a978cd52e85808283174ab2e8dcc3f207025014033a238840b754c2758683363236a803b68ad67d02b0b5e6da2a814a72c6d5125fb536d571cd69c6069299e101e7c1b579cd60758488a892a2ba14db4d0e7e82d86dc0aab95eda2c159c95989a426933d4b40e6cfa00d616b08ae94cc067903a9a0215f1c8c797aa729b05030a217d0ac4ab20d0da934cfad2e34f8257762da7951ed42032c2a3ce034e786c12b461e59f9636c9302f820bb11ae60
                    else
                      0x1520997a013c982ba4b9b75a02eab2ab5a5445b8f94bd956229573a66d61146a5c91536f1fcc164563b0ac519a5c6060278d8201625654102c4b975d725df2ada64a2aac5a462ea181855d75e240a4452efc0966f608dba369de08e99b53207833547045adb6b91b0672e6484d3dd4c42e248a0879bd2af4cad93a6990c9a018d514b0ea0aaadd375eb0c2b765aad32c5c71e8124dc668f49a6b65a1b08f01d8eae3cbb8944dbd9387d03b394d49d84c68dc648ae125d66a9b51159af70fc794951a027945673a1c1c230bd32830268a89f425dcc5966db2234e462858a243ea10a92f124e3a75f71bde1a91b542299e9a72e2cb7636c6937ad0ed7655b02777580af89242120560bba38c62302d2e60554f6eb37056b5d3355987ab3e4a094fddd9827269d2c824584949a0b666de10ad79a49865aaa04d3962f17281c45d6ccdc076c02f9359e9cbafa75c5d60dbb64ccc5ca0065a3
              else
                if c < 2 then
                  if c < 1 then
                    0x909aa931afac21145202a0d9080345c16b40e301440d2b25c0a73d6a9ea9a02e8997316a2144b18630a8aea4d2d5b0108682f570365f06415e031b2aad26961d0bfbaaa18b08922c0a66ddab0504c4eae36ad3923ddb52b04a3a2d461d791487dd4b2ef494544d3b1456f60269a2b6969438c9c8632b44dcbb2b27a222564e9449ef468a5120e3158ba66087469847e2ef09767a6068b1c8c960a550918d8c0d124a8ae0265ea867306b04d0a20d80727587160a0302027be388a626913cc002afa38e654c1931088d43a294dacace5a853816f596b5c5d8155a45c0e5630e8f0ac42796d9571b8248d8c7c7470e686b8af62f989774eaa3f6c01e8496eaeb5527952e28a0d01501c20920ac6bac9f5a6acdb5d1815cc483206a868a4a48867a8167d244bf305ca17b0a4539192205940da4b0515079826d16a07b2c49e3b6e6d0861d7934898b840f3dd9a79227079f26f8f60b6dce
                  else
                    0xf99d6509e18e6c786b7883a0c0aae0f1d0490e2b48e563c26ce6be541164e0d74b232281a84aeb4d2a6010b2832ed6528d55809483d44ba60e6c6af16b8dbf82708500139628da3db9cecd8204753942e85f5a68d5ddd293ee8e389e7d566966595ad9ad86966fb08f6e280486cd083ea2d272ee64c95a169df98908575641dd6ad064978a3ac9c7d1f027365ced004e94cd18a4d410f612cc83257310f4069c4c59aa3454d4a2c012f51acaa399048d9dd623cb552c098df9f7924502390950b4ad91a076883357ac4b227002cbed1b488d0dc1c9e1140280d22e07cf501e8ca433d15446c4232160076e181c72caf2e62909118b6cbd278dd35f3a4500bbcfce0a145e93aa12689f6f782d673527a11add511aa72abf4b74d4b6e210a8aafcac95d2418baafe29d84606944621ac7b25a5571950b953b48e2fa50da171578b397a858cd0f007400a81f1b78d53541af92431af6026
                else
                  if c < 3 then
                    0x10290a4309c1c2f785a528264be276aedbb8f97020d79133376c74c9eae1a8af2632314fce3d911aa83aa657d62c465cba4380ac75121233e1a4d39ad499b550e80a78824ac626431a424d1c7bd503d02e11ed6791d4359ab11075b72a464746287422965c0508d934571e41a57ace048a434392c6116036cd413a96d0b5ca449752457bf8f2230118adf024e590ddbd0df97b4287583d44455a90d1204ec56cb58996567894f236d1cf462f4c9c61ee240682e8281276c53f32e40820eb865c4eadd083f12d45aa32a83c02120cb401d154906bdf64b0d50953ad57437a10f790034d195a3421268d8194a67400b6ae4b72557114840b2759611b84a9831b5435019151ae603610d3370d6fcf83260b2b0825295ae4221bd76503389c7201afdb95a520c4b5a3248e3039823c0282a1817043a19299da9e2a7c311282464ade6086cd25532b02854a0fcb8ab356ba424c68999c4a40b
                  else
                    0x255c3953141c1d3684168ed5950aad41a7b6ebb89870c2e7c2d980c12a88a275ee2f34345278711d05453a237b80cccdbb6a0161d4d7b59149f20333b04a8465ccf7b4ebb946217056a712bda70d8567c1afa4a06dce06540f596662229490ac00b8164ae7c1eda66e95bd000d8e2612baf37485dc5d8b4d3a8aa61258af117adbc0c39498cca5e0046b054d049b70a85025ad2cdd26ce6411c07912d2c70a0324209c75d46e4832ddf82a8de12c06ed88d481471f9c74f9e7262db3b1465b042c56966ab23b3236d1386cb804952b1bb93a1591bac5491458a1b328efd8dd26aa2b4916e43e052c0af450a500336268daad89271f75fa27c0d23c7ad682836a464c8b65c1282da4da6e965cb1aa55aa5c642b57942256773168d46fdcb05a45eaebc8d9ab608494e345dc089a06ece7660545164ed3eac7c9966afd8305e19bc9bd24a36190a70f12d83579f0a4930175e3494a2280
            else
              if b < 8 then
                if c < 1 then
                  0x1049b261484555255a0160b26062a0613f6f646cab281cc78d16f297d6165308a1c5b7672f91435ea584cdd53372661475955b314075222a906e527358b567caa2d52e126d57a4eaa38d101898b6edab56e9f29048032c6a8878e704c8be5400938283eb3f489285db7064489e7a5496469edfa61a6e0876885d550f00364eca0d730e499a64dd23a0fd84d64c9c9a2e5979e37082351d183c26619f0d803d41918ca0a29ecc23f9c1c2314f5eb8b768cc317171f2f46686da1822634181424b9f281c63d6569b53161471e028d47ed1309031a19bb05ed08284e7476a988be232d0acb9055c15cc8e3fa2e5e493c44ace3a610acc138eb2bf0dcb74c7293805016494ec20865f24c399ed56346c36ab7476a910687ad3e528162f4d6195b94b60c5a77579b089e5b808d895558c0bac202ecc1ae2638954e6f04a0a94425e1eb371e3449d9e660205c5eb4fbc8a1b94a74fde712435b
                else
                  if c < 2 then
                    0x61e85461cdd3751d4dca55ca44490413c882612e0608e5f863c6d18951f9876fa3961e129b8be0ee39073e6a79811d0bbed12123f30210b17ecd10c482196eda74ba8905c7b3624211939760a0c27afa10e4b6b29cb520d7d6a8ac421dc0d7cb19a262bb43a8935284545422c55d996d2e15d886c32fb41d28c6a725a96710a0ac0e89cd6e1035291488d60b64b24228ef531201eb39775f9b717583e9c99fd54000ed1a7348a62d552288e1cea7763a1387235fa9aeae5518c7ecb2308864142dc8110f007a61d1205102a1d1e372ecd038f4d3c157d64604683b31eb1f0e90500ad15081857640620b379b2b196852c922e3c94f15dad4d1019e86a2222632861a173ca8927325b22e462356715bdfa209a0d9c9835b3ccac1349066325b7ebd68f246594d7e3c7b72d0b9616e22b9964c93925ea9414469859eb2a0022c0d930339ad8389ae2a764c4364039f130cda84774917a9
                  else
                    0x182ebe6094dbe367da2663386e01c26e93af513090b72c8d2cf0754ae56e565edddd07e5521b4576395434c6b666c1c3c0b44f0236980335a259c462b224d894dab8094ad442cd4e01769ee2f7af654c9f1d409a852ec07f42e1dacc150ea96e7da78d12dbaa8425d03697e00afddc0af08e8eaa4e94e6b604b9671dd1ca0dd68b064499b58c05589e157da9635f924f66858200425c5721dd90c9c9df76a12d56c341adb6ad756269d84a8f5815195262d2751d2aa721c736a038f492aee1a33ac23c70a79f8b80f12264b75fb3bac0f174f22ed665499d8940c40c8ce52825c8d50f2ce1836700d0ab41006ba7f40f524a90db84265140a10d6a4bcca69d3a24485b314ca7a8d9a327464f22523c03e3c40c028c9e78e18aa94b8ea27063d72e802f4c827b0febac7efdd3934f4ab5606ed30636051a115094e0a1879d461815737559326f189a072da203535301114e94959924c52
              else
                if b < 9 then
                  if c < 1 then
                    0x89001b06a45b68c8d15195453277225c49372a8248323410279ac012bad096d284d91d22a91541cb081a86d4808017a787188a440d5b330ce572d511d40c245c5a96a403b172d40570374fa9751d44974311569cb8f1a3d5d0aabcaa2bb94848c44f403487b06b545245eb2b43975faf55e58a4d9408549e82668d1440002d2596a555311b14b3614649c849484c0248daae2cc42aa19651b1922ac98865db4a5eb854c14c2655706668b0c2e347aeaccceb515b96923165e37261b6b8d1014272421e9f3c760577af222e1042d0f5189cbaad505594550304f0adf4218029056d9d96202f511b69604a4941074929b098805ab36ef9c8b0569d2b68f011978fcecaba62c9c70a4cb27c97015ad24fbd9e7218ba242ec32e7df1c2ed95a5bcbc310312ef9c973d0395b7c3b7152d6466334c95b2010af9d58c2d1548eaeac851bd40ed21742420912ca9b9b1295c45647ec1da68c291
                  else
                    0xb958aa6794a612a86516754b5ea200c5e3739f2daa5489d6062d3312f05258c06c4474d623c6ccc7a35e45d8826e4e19255c6ad015e02d96053c6b07c13826996334e0d4d5134a6e0410624d2a81838063aaa73524984910ed9a6e6ea554eb92c2033041c1b0adc14f09c859470283289d24306e568b3d288c5acd5f2272c0ac7bca0a46074c78f4f4ceb732c601c92198de500e92b1c894bc24f91b2be409565e5e99717115a67f3a7b906b69128e4e33516f0ee04751cbc14ed83b42d1fbc0eda3d8892d93b217f0415405aa41ee9ddd62b95bb32b22bb94769296f1203056e2700950562e10cdb3958dc4d25cfae35565658fbabc53f6830f9e1d002c5b07c6a687816893c290ac8522a85562c2104ae9852356ea373a11ab5a0c414022e208d76508239a3ccb2a4b1f44a57c6a042f62b59ad6907048ce1438069c9109cea95086a87062618f7e65a3b7d3c2db7ab14ba58101a8
                else
                  0x3859572844141060bba236d02cb0815432d7983d0c813339899d96314a7853201c343e5692a654af4e14743833f18503a3800446b1cd2ac064c0409706cc97152220d30210bd44c5caa31adfb09420492c23193e8c8d97cb4fb6a4f4ad41714b3f28b9b4ba8b4c8376c64395121b0b31014cb2c760091670bb18722e9cb7189056445c599302d87605191d4e817cf141c903a8318202374801b896b35662d9185ebc11b97748c0372e94f6c641992d3c89990f255f9cc8b1c74f6c3122281a1798285a553e83b132133928e564fb7166408c488834f28cac9e7841c1ad434c0f4084fbac9c440f6c7b405069a1b0fa85a727df0ba95e0b914647142d35d3f1af17bc924e33c4e8cdc4a2d914d453c7dd0a5a839384c9107e19c14a906aaf462a715aa4e4326b08dc062266b712567b5740a460642614a8d7d3c5466a30930406363d68bce18f29b5b90665c5082d314f4070da901c07
      else
        if a < 18 then
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x20dd39ae632e3f117464e2865f8909c0b6d1d30d068034224ec7920eac62eb42dd514c3efc7895d9b6b0b4092473e03928c205584040b40e491c659244448439e264ee2923b23c2a3bc380845616da12e32a296c4474c78844cf0e72e29676ed28209d6919eb27e0746cb43b22c8a0b4266d73a7e9a477326b82d20782325664d3b82ed457455d3bcac83f260681d5e0c12dad5e7d99e2123d44ea153107ecb22745cb54058c56382452d989e6ac1331aa10b81f166a1281360dde41981aedaaeae689ae8e3b1647599790729a986e13ab9582fa9368a004190d4266ea8bac289e5195665247a832856380431859050209a9672fa23e0ce9b6d600b0debbd26229dc3640b189edd6197e3d9dc9ccd5d4aad45ac204c1061362688c11ce103c119db6b22194290ea382f0270c0cdefcd97048116c4a6963c4d145491ac5ab14d29a3c54711394210dbb74691a21c9aa3e7e7b292ca33e
                    else
                      0x5ef4785107daa37300a4e1a317764800f37414bc4f35d1ebf39aacad78d110558c80c06ef1c5b054014c261c6b976ca5a2148d06239d4e725960c34c691d40442aab0dc0d90a51c279e4eddfb431800b30702a441cf95b2ae5c7807e498987acd6882a906ab4e69c60a55962d12c03734d9965f7cfd0871683c3710c02b4b0db6c011c0f8eea1062c6068c24a6eb73f5c94ba3386b3b2d875f823121052acd2aab0ea5184d93437511c9210a01c3aafc8d40a223dbb716b9ba559ae0793ec149f6dbb2540c438489ebdd8b01387121955f5149d83ae290dd36b2d1b815a4ac824e79582a640796cdfde375aec24a7c2c47f2802848753a98ac28410a4abad86559127ab9e37b62ef5286295975f782c0263aa2f4158c08460955a97459bba8a303a6f4df04c0b873046b274d0720abf505ad1f040e5a30f71b348909f01b8ca39b0525d4350c12be6928f3742fe4b8aa66b842300ddf
                  else
                    if c < 3 then
                      0x1443a12d945d84d292432d593636c0f4254ad68a76313d98a11c604011635ae5c5da723e7b134b222e0ef89d9a15d10b8f7c85450b2fb80e6d74489558db8a4671ba30d5128059d5f4345db318d0b281248ed14ab0529720c8d048d1fb124e590c276944114ee68c2eb0c319d6636092046370d26e14a8f919766fc1149e6039f9ad92b8564631707706afb69db8e64e841cbea6f176efa1bebaf51a2896c0db65647424cb539b9a2e627642144f6f056d5867df994151ce036a90a0297994c34e44203af8bd61668ac9b0b95cf39449a27af16581d08c9b24c578b45147b37ee631e90904285424e8c100819792055b070f124918f5507926ab847b6e2b65212bb07b45d0f350a60f7109f10bf39b000980eb5689d84632d62457c354561aae2bf4f25d94189c08a043af2aaa865254c95845bc4d3a0b2616c81d002a618041913c2060b68990cc9f2e3af89109358cac93a907eccd
                    else
                      0x1c300774055b091df4a5651d57b32f04f6d2d649689de87007579519299d82f2dabe528878d794ac07457acb48d4d70d4cd803a4236d078b623d892545aa78e56a88c05e8b19330225244c8879116cb317a3928499d3310c0101b0ec3002c3a3d536dc52856686493c8a451b506c40116e793241d0b34f32f505b5c707c0f651c7a6c5bb505da5423047d1a928e56454110d7b2264146f44846ef9ed76a9214e395d1c59ac86d12639aa2906a0c60cda52607296c73b1a31bc066e4c2429cb57701f5640b8d4979790607c7c1937382a24806c3b53f7eebe2556d42b00d31d02468a2a6e27c6a48aab8acbdb56434c55ab73563c353c8b386d86c19c8d8de4cf972c54b9dd39f1ee4b835ebabb8a6429a35a804349e63244203821f3ac201cb86a4053c5289ca4fca791aa33a84ef5ebc58bdaa6a9c605c8630a860dfcf82b61129776d5aa28664f2cd0a3c0328cc87a382049166809
                else
                  if c < 6 then
                    if c < 5 then
                      0x145b00a2529c9650e1cbb721282091da8bb04d087bf4838a7a2873d1e90101074ed36687afc292f94140c5903970e98c58c3cf49237564938750b8a0aa5457e3568140d4cb44c55baeae623cb3edd2b81caada10335955acb163cae36a898e8cec82200fa9965c82f6a44a4b402961d9c40fdc701e4803150800c15933d54fcc4b6d5d7aa5c9999642fad2dc0947871b488b5994c8ac90046d3827415489716432268953b1167c93f228ba8c78c2422f4a8b8d2d01cb4cee2c137412500c69b9ac6aa045ab9286924d1d27b60abc3b6e850476dc9a5f7ee56a296fc95d66652349263454c9e02a1564a41e7a9d478b575f6158e9882706155d618171aa18cd86b2519ad029a10c1a83d77285a49a755a88269fc95f79d3f8add29da0edbdb6729bc14730da25781fad994e23a307d58b6d2091a88d1d8ca8d07235d0ebb3bf42490015a53b62f6c0a5d42d496c18199a682b2078401cb
                    else
                      0x380038d296482e9df8e23411531ebed34b6a4a225d5ca113d12e307b2430189201179c9e6e0165ed9751591184ee475db48140813212036948a3244e851b4019d9d5af0043817ea2b621453b5c78b997811cda884d6199335706bd15fd164b2cc86a49e9f9af49d59f02155bc1cbb794c05126cc8e1e28a84273c043b52916ab77a50ea81ce012b9145a4f7a794bc7abe7d45b660e07ed429430791b43216219986e69c2c12b8e683f0261cf0a401cb48dcb31a136723ec317800e497201cdc94d89588b1ec0e44ce1051d4e82503609b0ae0d9bf4d1afb30d29e4708b2f24253d1b926ccc020cd282452d0835245aa1d2e9c325096473fb69ca5dc114898953a55a9a0e7483b51dd646c412f9d5ae045e39a587010983b6ce1350a3c9d514260c02ebe4b08e9695b3431e404604b17752d8494b6474141786c002b8215a66621cc1358060e121c1b289bb634a4ac02ec12400c8e504
                  else
                    if c < 7 then
                      0x1eb335e55105452633969415d882326ca16e52032ed1d881d118943d0cb1e67221c85c37022b891c8342f4d0e1cbe86015750033e005e047262c796d601d18c9cd8824e60002826b171567401025214553c8832c1441e0d5660d8eef0298e26743349c8ad6930cb7a68d24b7c148a740d5f157454a80942d3de5f384240b320519e80d077531add500c3350ab86140a9f0453c308195c15cb78cc192578768cb3e42092375a9ac1f01aa6570ac4f20e802a5b68f5330409281c628256b307b046b1e37313d392ab3c1246acc049bf52fa7724c80218394555d016b6af6a58e5160cb5582c2cd1cfc5aa46b552baef12596b30e943c24826731d6272c3ab23731002422722d56b4e51f480a12f52753a266217a9090240fae4e3da70a2b2e2176c375442c116b1218f2e614c09e6c33362303899cbec92603c34b9a310d0905402fa0dcad968d5fdc6332b369401522124e68f436701e
                    else
                      if c < 8 then
                        0x16a7d5aafe6dd4d75f207b4105c6d7e89d905041508c94c72c9d63831420de4d48fb85ca6223b89e247bc32f351e419886d46db296c40db0ab0a4c20f43c9223248c19395e0bd0d9d8aad1f204cc1bab7859f2609185014f3482606dd2d76a8c90498d221b4371ec99139b0d809efde0f26ea92000b52ab605225c060cabd3230a2d1c459265eca2177cbb20978887ab1e4a280994ce405d989a8a9d2cbcd09d79aba1c97971993a4b1ebb48411de5141f4e88585b52379012b00eb371c9463142aac06506c92d3175bd0b861d40037c21d5415bbb1e3e53e595558f20ea92b16d0fbb624dc09babda13a514b4f92d702ac0f4d4c62b6aaf045c63a643454b7c80eaf395e78c164c441511679a36d6ea042219b39154fa53904ac06619c4a8e2eabc527cfce72642ac611205a156db1f341139a648e6bc8c344890449e3cae809349cddb1f9970998325562940fcc293675d3e042acca
                      else
                        0x1500802e3d9bd8ad125210009487ec2b2f20b67825454bc77addd3a51415a98ad50ca7ab424798fab0b260d7263ebaf93052d1314cb51de40703b7b4eec3d1cc03c64d550837698ca294f8c8b8a351b9a241d546a45f466460cc9924429d731d54a54b40d680a53804a168a39efce175c083480965038710e1a46345fb28a0e8182e72e36105a8b224feece6b20f3b3940288b560b414ab4c9d7508c9e3f506b18912fa3a952d89548539f252943570c183d233ee3d062a897505cf9600ac608ad2670851046365f06b3fa0c5ba954e05060c9d388a8ea1c8aaa9f5d6701920bf4e2597e9813e3045a9fbf55ba15a0e334395448b065e5862d1900504eaca362a98d9124ca90b1212a17cbeba537683cc388e7c53c826992a1d75862b6a43a10148d077c8cb3c123adaae1ad2270cddac066a54aa4668c15349473a6202630bd5564d5ddb75641c5b8339437306da4716fc00e5405291
              else
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xa8eb6729c51b8690cc0286a0969e798084e722190271aa3ae65804727613536847ac6ac0f3baa49d18a04572a891a6180738c8c005e71a4631146ace25d336306144f2c116bec89542ab995e6e242d53950fcd703db559c0dd52af62ab9223a7d2628c4873f70b26567292db6e47ca053951850e5fa0046eb237b29fb122e8eadb11e8a57c1152253111da651701684c5437c0483d2444862f985cb1fa376d860af22cba326d438c826d85addcb4bf42ca72565f9e36283ba70d04385675a041800b528ec970e1ca4f0f2c8564e9b22dd18f1083aa85492a50b198bb0b5edc29349a65896d18363ac343635b30a0801b262f1419214c4d36f0efda86b2b4aa6646bca0d2fc9050efc7146e32b6d40d956e9c817be8083c66523e087212947575baea6b422832f149d6379e9ab0ac24fb53a4248e6855690c9785ab61b17c022bbc0644f0ebab92d13004543344ccb00b066b054ae1c3
                    else
                      0xf470728e11438640a9e4a7ae8760c7038bceda417eb992242cd7165d414ab1864fba1251bd81326a8e6b55e49aceea537740c868e7c6c1873de4625090caad68e3f9ae2a205b56ed43137024a17cbd9a24c8247f18d069282733b2d0dcba2ce84037266878af40348562d25390585113555d56029839866d441bf4ea5c9866d5d556c8ca171e70756383aeb40425d68e8e8d290d288310dc3a583219f8c79013a636192121a83db9183d008c9da474ad219b371eb208904be6e08dd68569d2f5b45b5734b0ebd8b2113f7aec5849c6701fb40689808417416649ed97875c5953756858af02a8be48d3545458c3af2901a8751053295e71b9a61ec94d43050c058c172d611c26e85a0b4ef83e06049f4b2321cb050fc7c3b22078c80105bc6ec57e0ad622887914522a07032c32905a714b9bb224693c53e39513476159c5240edf26f93433a50c347cc92b626cc04e5aa07df343680a
                  else
                    if c < 3 then
                      0x3d0bdad0a1a646bd1c2a30a59d2d4a934b6205135310f31aa606c24c66f5a1e05680b9686d0750d0bd2f3da8245156245c16fb45a54bbeacc5ada2aac14a47626b6bf2d3dc5e352ce821974c883172e3c4465da961baf16159cd1af059a1ca23a7c0f2fdb8f35ba58c5ec2b03152a772d17d68d3c2991b22e32bed15ce4b048bc92b8fd5150ef0d6f4e4247b62a03b94aa41b04ce4f100a4df4f2881d4c22a1b2aa5bb1577a89e16f138f84c509b32f8828bd6c75b82a5337185975cb88c90a34419b7a896bc35e05233a09c8b22e02a29943dc00bf812d493397bcb83ab1da25ac3a6a7a6a2293451b24f0ed5acb09d85491a271e718178a42d0074612d0ba346c402764351f0ed30b808c975b080d64855e277405f063969add0459852010d49e788a911ad29e8d614204c5ebd4383f0e1463cd458a950055c2d6ee89987494174c5ac86ac16c80f7c45b113588e564238f6579289
                    else
                      0x5d0af6f7984446b22c7362c88f7c15781989845f687e051b124916ac6ebb9b2161ca02b4cb4173de2bbc3e9094e5dd21a7296936a452550c19897977ddc55115f083d55cce662d25f50a4dc81e488cc4f08ccb72e1faba44d0927b55db16afd79d7af6a84746631db22da24a8f56b62cae0a498e4d1668bcda86754e803666ed538d838f62c481f70387d70a44d1a500e9b60508b3616f9ddd3c18197453c2b798470165a45d6010b469c9249736213a6159c4e847343e7be46c07de15717c872be55eaef11c84740a07b87acb51e38e5bab5cf8cab1d73fa42208b84e202046b4811655c1c8a3165119f44b3364dcbdc40a10592766e53a4e21960e092b95940e5070f5eda7ea6b56a0204b82f643cfaa4c5d08174a4d98389a0a69c1a3ad2ea5f66912536f01fd57132d3fbb58259ab46522761623aa71013c5d183bd40c4eb3b6fa845073c3c4b24d88a2c254bc068e43f747e359
                else
                  if c < 6 then
                    if c < 5 then
                      0x44a40b6e079f98cd5144f640844f3014f92eaac24c1cdcd6c767020b35eb2b96463d44dccdaa558ba5baec642003249c627e6548344a24884613f0d2194d66f181e4ee5588031cbaa42557475f024e02c6835d42f2055072988c606adb1a20233eaf50dc69a04c91ae59e8e8f56e8b4530e271866786bf5cbd31c0041a2886c4b8d29c8c27444cd94513092ae2c2617055b44d262d726ac03a6a467dc6c3a5a438d4fbf80603126ce0d9199454ac5ce13289abcea606c9e9a0ee2942848db839a10ed382b1a9695368e0572961298383da247040f646caca204c4d908967c71864b8c06d58c93b296350d254d176c1cd393758230d5293092d201a9509a30b982f573b0e826414e5b77c351cc72403397b64e219025e3c30a0b83188e78e530e9545519d931a68ec0954e92938349aa3539497746a5da0c1a93a8d7e3d74035026167aeb01ea56d446c6093873803650bea0b30d0887
                    else
                      0xb6b436a7e2005ce22864a5d2065906a40643674c2d621c18431fa3c164aa372847288b26c5b463d84d78a07197a006406af0c4e2111b9dae1531664fd0c58729a4f2179a303e50d9eb02c93a950a58c7ec50358aece0aa0b8f0e51724589ec8b1da2f80a2028e2032c3808883261a8ae9cf4070ee790ba18b1a40323c77af63a60f2658d130ab31a90ae3286188c8063a6c804524971a203cf73159294581d1e2d50e805aeac3f803c5c2443a360aa81091ae080248d7d64e2738f2a14e82272128b3f088503d5e3234e48106b05a642b45b7595e50a193e5e186b08cbeb36c10ed1942ac20880806d21d2dd3b753ed169144f5338da39a2cf299a08e255fb21914084cdf5e2f19b54090e0c6337885f46a269d3910f1bb80a72cb405b5b7cd69b35cd9d8498c2c087c6d05ab4f1ed7389699d6ec0333313c0c96a1c1cab56edd285765d1155aa0908b8288130535f28b578e2d6664f
                  else
                    if c < 7 then
                      0x106c1c2149fd618df047b360050753c0194028e17665a3df757d824ac9a1be809d13252dd04862a5a825d72935155c84368ed59c84070023b8058f202cbbc1041bcb5c9d3d05cb560da94aec09888b25726d148731adb1422d63d6f4ac41a4a50243ede8d2245d9472a3a581005d8935d7065c273d6066a5659774ccdcf39763b3b12afac90eabaf8861dc3737cf03581d78fab5d05b284905266518c82c2e4c88c8e28bbeae6b17b5438d4871e5562a8aa18806e5196cc34f1e69ba8ba55bc0ad5c610c138f24b9251de9eddc8058f43988cda1d55d6c5537e890ad8d01886038255bac355595a5e3549e0902c2200306871e49e76866be9b55ec30b31685915a5bcbd3cb805c5c0b41746ece3a1609602a98a13b25dc154ae5180521d02790a8bc78d0b1466a92a2b6721c43ae18ab90f24de9ad86a63868ad3b81205f5274dc2b2b0f9066363c238ade1408ce6570f60a52b88c516
                    else
                      0x13d4306cc06c4b2364471a32b14690a0a11c2a13356d99806e3c43f0a1d1b28519d111cba934390301b52c24946038680797078a3f7809d117a75c4a195ce40b97dd303ad52070060d6c5eb5e527e40e540064693750b47580db238797130f1d70c78f111e2afd5b7388e3d2a15d5474e586deaac1f3c38063997e74800317cc091754ea37b30304966d48a3d4aee0a0e6031b325e1786496240c30c39b52ced68e0d1ae422e791b2fe9137d702df335055c0aa8e5a9f15c3346e9dc9a6e292336a485d6a162201eda22307222041e0e4b9243899660c8db70efdf3546ace3941116a416bc1957f7eda92f4d3d0062e03b389a59726147c59e7eb4fbb5902ba0b8d529a303352cc4747453a1954972032a09889058296834852d85b170a1e0aac2a43ca0e1f1c284424d1d2c04b45227743111e4f216af9c4aebd9928757a441801a559b3ba2a01ad052009c2a225b746a25de941a247
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x11cedd5e7a70f96993d738fd55d6f2c0c74cd4417693a1864ce2eb584edeccaaa871e64a029a1091b31ab217df14f00d532e521900b2d3f6c59da588849a348d25099b32fa99e057c2633c738949a1d20d3e639828e5b54aa0cbc8cb24c0357985496b0a0e31645afb0cdd09284a84e63797aa5f4971510bc68b418242c90255897c3c4bb5b5612d3aee6c7a52e2429aadc300e502a594a88823319c9a7d4e92d5cd1bcda61c62c4b6c03b7549910a894d4a10cdd9eae35c409e41d8966c2540b4485b5856d5c74ee53a7992df0570c9426941d445975cbcc8f0863026c9058780a897b89cda9a5387af3e85e4a9934487a0c96da6ca80057f711bd46de9c34858ac12e3a90372155570572f2718fdc99ace6036a01a92d7ea4256355b0186b1e5ac3322dac844cc0a6cd44098258c226d3e5925c7ce37ae78cb84a01d1e6abe1df950cfd64cc4a09ab306b464f830e1c50d278c399b4
                  else
                    if c < 2 then
                      0xdd8812205e344b30aa714e9d5e98426aa4a4e9cfae0ec35ac3ce4234fc3a0851cb13825ec2a6459e39b17ca308b62caaa6a1451515932f20c1e9da2bcb0e196841f960c2c5170c5604276623271c82506cee2467715bd8c4943a1246f1f501a38664357337538b9eb4e07bcacacc41813cf3a8d6db8c10798040cf6f2bb8f508a1c9cd3470014d43e5c688810d649853c2c739188b5ae42c1a18bd9a469198d87b78555ac26dde78cb0152a6883f4672ba6aac68298361435796c4c1a86c8355a022533458f45a0296bd409ee205414f57412174d0cdd13040200ceb172b9590a55a7aad133f200aa2c791eee06a3070722945dc737af90b0b992bac54b3d8149d494eb968d5cc9e8e3f41ed976b1f1cbe2dc0e9e913810559f860168b96811838ca01decf7764704822205fae405342262b1b58aca1704844a00c2211c8012d3558b9c8e9ee5d218f1e4bc4f508a984dab0399053d3
                    else
                      0xdd4929eb4fdabb06f904256d0b090cc9a38a9bb1885412f9261e96844aab1bab1aba340ddb06d4ea0dc14c5a2c060b1a98c825d2f05f4b1892996b115b540b6925a3514e1bbb78ed804d89900c82aba372ad9f101cdca1e4c6c9980000930c8daab88e8a4a2f51b6ad7ed0f20062bf010e094aa027b92a6a8adb519babb52c92c651211f30d17c16f7612d96705dcb32e402a34c2c51a4443398ccdb538345bfae5a303ae505a604f8c131a482171c4d53381763c648bcdb54161c6068c5e2da63c91860c9ad3672233044547371624e4234d860e1355fcd4d69e2548cac4d32dee51686adaec171de0a408d16850118568086ae9aaaa1659785a1aa588580aaafa5371b04630d4ab26f2075f6ed0a319569e863e65c054764e43a8f48952ec07b3a310330982523182853dd6929907b22dd319f16d5f8d22f9571347c50f6948e8b2030b695ad802d5ad456e523955556d3778c89c4
                else
                  if c < 5 then
                    if c < 4 then
                      0x41b1a2e86a9d12b06df2575889b8a1839168de893abd8a3408af2e3e5279066a4ab8056d1469209940261c4d86578b4c00556568b0520db749a42292c0301ee0898029a4361244d162d4cd8e7cee2500361b81703c3dcaad09316120d2a32926425ab8610bad143a9e4100926086873009d972206c9b92686dba28420e6f28845ab11091a98140d14dd95d6d4e6bf9444111323ad23c08115e98304086321f51b419c195b28dda4f30bc1133111f52603c15482da25375a870886b518d7e1c772d913d075d191aa10533025dcac5e00050b07e8523631f0ebd64122342ec230ef068041283d66c58b835894f90b04d58e391a9c49055695b0d8fda4d3d6c76a1d55d0e761a62b3620940cdc3850fc0c448cd14923803b94a5d23f6f1c00346dde069a72e287c664b14ea2ba6a541f329939c52a600b3f44f689702cd09e3f6965108769b760988c690065494809ec822a5e92154ea96
                    else
                      0x682db423e7987342d27a0351233d7d35f1b02a341b05cdfae94bbcb32e229295d41d6b627402954ade000abd6012b049a15ddde78f9fcd6a4222196fc734205420714cde4847185b49576b976c3ce0150910a5350a893a4d492096f145f2246605973213d8980eab7cc181972208336246b392265139a94c49e3b20dd1a73279728309cb352d3d98d36b8b8af1ecbb142b319409a13a91664c5a6aa158eaa25f3e08ada581592b805c99960f6097024d6194f4a4912e1adc89c81bb2b0d408184827a913596ba886e333ab026e02a1e71b6ce1fdb30d2bb8b85af0e5030a997f42d2fa8d1d8d13207c674d290d9304dd8866c8a06490f5f70ddb4c463a1c3704e2c7aa954530e25f0636c46c494fcc93aebc983b26a91d59390257849812646612dba11e4fbc669385716a2f72d221ebf3e8adae4c81b865b04aa27d8bc85812a100799552831dacad795ab0a64f0b630981b78c1f59
                  else
                    if c < 6 then
                      0x58d299608bd18091c4030803d4b8c48070f08a1f22707106f4e54c6f1dcd38ee675c426d233932e63a7232dd4c01cec70b75b135ee1f2bb0051c90a7eb053c7e9c27d588a922a42c033645a35c9e5ba53001b30f18f6024a60d192cda2b7cf4a3ca809cac2e65aad58a120817299891d68fb66ec0fbc0a097d77a62e9e98faa153a6270b4a12e0e69286a552a0bbe0a4c82e28cde2a8d6c3a96ec53295cf13d4688ce09254d11d2e7a2526619c1d150cba2a726d04a6ce2116811a816eb80b19a7808aad2ea554d5280e9815188021849c690c4ba3c2405a10b85933572f5d3a2af39b959a322e74d9d80d41aa65508819f3a7b49653008104a649b4503d4a20d59d085d2a77e98abc8e19b24353814bbd484150f323b590965aea515ea484a8e88031df50136ce2a3e51488962ad463e923332d4c2b5a690f954ebea9808da3992ee24a0365ef2d34e5a2f568200c9f227ac02fea16
                    else
                      0x16432c61502248e06c4c55712afbf129d51701207bc68d21bc416521971d580566524244a6a3ba1d088972eb8d5551e0fbcc4dd358c9301a5750198418fb75e726b6bb592559b401028868bb2beec81e5e691c869762931e5515e62a86450e4e629a084f418861f307682b353b1808e52d2d41823db0eb515e595944d58489d184077918cbe0480f012e781aae41d3237159e6062f505f059a13216fb28e916350d7afd959058c47348231a17c7d07ce692c276d32f9f74735315d4401d783cf015ef255032a3c496218d12d6f4ca6505574a76d4543153186142452ae6cdb6101e4ca601c48c117e011a6946936c542d4c0de3606ca80d358021b344b16d596f8aa39068ebf134013c4e3ca9e367d3b308692d5097945144bed2f0230d3532394524162cde06b13a5925a8b54ca91dfbe6269928adcd260a05d29629eb01222da108b1c3db4260c29b215105352dd7a0d9490696861f
              else
                if c < 3 then
                  if c < 1 then
                    0x8ab938ce230a0a6082725627c88979e889c74b83bf5605c6b05543b695bbd1ab4fc1206d734543d448af4c359196c285011d75213310b826803304c147816f7e00082d928f7481650424294d8966207317403d5458a55387514b4ce830b703cec182b112d0925cc2184839250bcd21b8d192504d4a87b87663280ae7cd98ac842a17903280693409006cc02b66f4901618a01581d1b2e2698f6a18e35b262301b752b5b1e9543f5914a8286b0e599ae46c3393088f50d07392aa288b9e5e6b122706e01c6004b40107203b3e751b0fedc320c8258069699b047613c3ad2c4e9d419a02e1d9b64f650a83831ea206a560848d85acb154f4f83548c09e7588d5c3c60e2068e581f455b17e6171b702ea8fbf284074d294a0b218cbbba1aa2c72d8158a6e53b0581d541b06ec8c78be323732eccc7aa0dbb256f00010aa51d13489dd7ade3951c19bd0b21e7deb65ca201f382570495286
                  else
                    if c < 2 then
                      0xfab5f12ded09293ec80290e44b073d11b123a2bd44f2c2418b6e505efe91dc04544b365e1326c68385ac669d270e0109887daa0515cb39895aa4412804241c71d50528679a44ced4e78a26df13813396f3501cb821532c0948927056cc88c25ac5500602732596460ca539c1042359bf78acb368973e087d8d81009233a4d272cab11a429478dd79e7e98d8f79f5ba478ace810ca54ba517bd6244633386a1c4ae813116306bc82519cd784cda2364f8b9e255ea357856dc61302c01044cc39a820430884e8487d22cde06e598e1699dc4610c7e0756813d88e9395a476f514aa63c09b64f4b590dc5112c903176ee79b7b68ae0740a5c43ef2f5e3e8129024103d24f64580136464ba01c80096089463a0e1036175495736aa247aa878c74cc0db5ac0c11c0293d517291d052661cd84dd11722451b7588638848c9200932de0fb21192330b2299b6a0b2402ecd922a765bf02b49bc
                    else
                      0xe45dcc04cddd49614b8b04d32850152849b4da167160ecf5ebeed2b22ee93a14668b3a96d4b7c4ee2db2f020c98b118a52c4dad8d4db138746e02acfad90853d5da4c318c058194529f5e4a74a0d660a47959e175475c3049f3a4ab0a0a8ef624d80542138e20db708f255d5319ddc8868c217311a052226446b4706566382e8932903da911092ab2c17929225c093ab2ac27638d361918c98a330fbcb8c575c8c1cd5b9b46a338ef035c240561daa0d3d1800de2087804073318b1116e6d33570c40e731091482785d8426229f8d21b841520dc2b8550a2170924048b1b14307e8adb48c1150008ecd3299d8925229cc777c8b762b870b8276790c14265432c1f5f405acc820f4e422ea4cd5290a31532cabb53aec41fb449dba951269812d9b092f499c1610a223271174d3f2e5b532e0a0c7a7494b52a07d1ac0271350094ceb11caa2a3424d71805db258928bd60b5f19a95e0af
                else
                  if c < 4 then
                    0x65f2e7c91c864574f232b451b25ebe640742dd8286626af348c28d695031927214dab04dd308180ab15708322bcbe62d54f171d5490abc4c4500740f97349d02c08937daab7005ed9360db0b7a1c919825e2a086a056063552848b32e252038f49a05c18c22586b75822c5f96b8c9284a9933070ab4c6e0213b05665c2964c4d01f71ebc4a69ce078815b240f5c387a1223a0d56443569cc242619a065701a85363c0801a9d21fab11f520d28a44b665bd1a8ae7d2ac89bcb0e58b350a58c5c9a7ca0cb764b9b9f607a034e0743364c7420cf17b636e472cb8b70170e716c48a6c94b5d32a911a5a1834ad8e2f3aec8239cbc24d597c3507684e58b5369db6e0ac911c063df78650d4352af5c80ea2ce4031d525715c020c0a9931890a3988be5984cb9d894ee14ca9f812b51645a3c7ce535010c172c013554bad51e902d40d262a503d93f6414352219c3a32a745aee5480934d5a7
                  else
                    if c < 5 then
                      0x160fdb615935494c85bc3d71c4eb4106d04f246df3d7a0b5101570162ecf03b6400c196a95a594cc2d5ba8c1994c89b08b6e07179c755b3742d4dd34c9ad13cf90b4b2e85c21ca2f337ed1d0330042521120d033882aa59e6835d5e491c04ab6f441a564811e027a096ec44838d0abc4d14f18a4958330b2c5811e092c1416c72b87787410ed1c1b0aaea013740f32748eb048b5daa630f9acdbd7c647aeccb959001fb084659224c3c6d1577dc4c4d2cc3bb240fa338b0d04be39f8c94c84c55e740327410b460efe0086f1410b2304aac5d5caa05ae563d4c121b91444892be8e8357e5ca8f5f4674f5b81faf811efc7868423e080e211b09285450256d19c7c15b4d61829bca19803701c209cd49942e6243596858241531f89960205526456a4150072e196a18c2679edf06f8ad8983d80d4c08627a57cac5a48131848ae74d18d05cb4854e5b4c96c1e78a05d18c96e8016b5ec4
                    else
                      0xd0731121a7ca2acadd222a91464cb220230ba74b54adcae9ae5b56150cd9178ed1d34f7dd201b562856e9c19e248535f8b3e3b4592e4d10605b2b00b985e82aed0cb4922c9045a12d6c4242fad6dbcd4b3e43750c1e242496ed1c032c5d8b501b63d6c851b4ecb95923dd8e6c847b95092222aaf55dcb03ea0b5b25897354555e60047b23d30c52b2717046874a1b47083a79d21d966c9d0af225b05870b2110861c60e446a0a78c2c0398f754a63ceeb3b9eee1171728159172a32eb4b4c1a253198e04f6b3c6128f8e51790d56ca693d10ace4c04a96c03c66f05ae7aca87624d2370f8a24b2a821d5f06ea756d99871201d4c67527371ec5e184e4a2823944928bb24b522000613a53d93d8f542251e003a568e265e6f508d47e7123210e994b24f21da1a166ce0761122b0005bebf259ccb3611bfa904693b48efb91c699d96f4693d77400a24cda2334eba5c058fa5b7648e397
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0x4701e5f1ae136d68247b2b95d5b7143d63f45a3b029f01233027b774d4007736e5a33e8dd9c471093b5c4d14bb23598112c2b837d2040506007de30ceac58ef4249a87da8a431281f1c6c9c256716ae03200140039cd788303b0275670f832641066f1549a6a10806e5e8455ab242d23766c5386242f282615d4858a9e664d480ac492cf4728d56aaf5e0d2d6c9a00b1cdbf651ac880ae5b0a58b1d967d5c81cb4b42d18eaeb2262282dd72e18aa3f4291aac7081a13719acb0e0431a17ad0e416b00a467e9a78e1ce1b34bc1a226a9ca90eb701a196203f9d0d9ab56993141a3dd3731117cf4245292447dc405421189643ad159e3dcbf5e711c66634386165e01a62798166780e404c348bd4695b4ea76cac04f21131925f049a6189a87b65cbea4e11382a39139808498ab6d015a3c96b46426ce85766ee595d2c1a33d151081170e0b7936c572c16cda86e45a9534a25c72347c4
                  else
                    0x7e0a996faa5a24403b6b13834d0749e817d251e05d66b494a58ac314a02292c1c3cc0c9e21c9d060231af00a98439725a2650901819b523834d302ae90a57afd5c056e99253a01dbc9401fafa65aeb7ab10a87b0c0647872c8d315085328e8985e6ecadb2a4ea6a4910612a1e293bc9b140ce041449fa8d432d196c7c6675ec0a5e569d63910195900475a5d1cd2a061ad346b801da2b1c35e6f3a5466038d3129091a4366ae3c1b58589b52291cb37549ca4f4fbe47218943ae20234ab5906acc0b0234c9b02393628d705dbab3ae409b5a08431911a3de86f24423a04b32670a9420818fa7952105b10de017540ecdf48c1c2844fab4158cdfd45448480a559eb01b3a122383dfbfa6e693a8c98fa739346c33a486a392aafc7a95673454219b3622ae819114c8c527461f915cbad41043ce8a16397c0fd4339ac1d2978b02d8748ce5286f2fd430722010d32db940d2c1492523c0
                else
                  if c < 3 then
                    0x5ef6066f5b569d64a84985d884851c9acb899723aa10ed00451f93b72c88482fc42c589e88f0c68d3c16fcec05af665208625262a3e1b7a0edabf1b445191f203d880b9596523955012d680d5a5c29140910d1a2508c148c23450034fa500654108534223b2695dc4e240b310d84842211946487ad83121680d06e1d00a23e4b83b01b017d802a88288d3cc0a97459d5e23a7ad048b985d52b3e81a384aa4600ba9c39f82d1a0ea65440f3a0c342aa8c2606ef5b0a6f7a54827025234e2e8cd8cf91b40f6c45e7c85c2b9b26f0456d2f07004d7a39574389265a0801abc3058aae5222f0984564da5885446c07017e81b21059973b3572c73617205851ddd9095a2e9caa6ae8101f505a459855a3db874b72e330939c564702ca3bb79dd1118089126296be36bc64a18322590ae2aac08b4b84081e5a37e50d88b8ca82b0a62c243b7205d1e94fce9926744705dba98c394a5b22d624
                  else
                    if c < 4 then
                      0x181a4d26512a6608a8da3a521293e5ef54ba6ed5bbec1425b0c0da5167125ca53cfde7f5cf2d0880bc4aef5e4d796a8603af97c146597022b052589b51f846c204b0a4958462cb4b83155172e6a31895400963d7981396886e0c30c3433ca447032a1246ac78f1d607f76c49706cd92357a4b218f12942a904384e2c6be32982df4cbc79528ec843676909b6c695c8b63e94baa9d988110112fb031bc498e259d0cb9f87123edc322163577c698311610c9b8161d2e36b1a26a8b86af29596a4c14169f5cb9f3dbed8f4da08efd953126b91c2a2dfc0fc64224d1786b768544666d8d7023ae106e1c081b8d563398c0e3874817bcb896b11a4801c425688c83374e917b82f281a4e2da9e5e1dd84381cd42668443b39aca98bacdc8acc2595099c92232a1816e8a21438c0aa77091d405d1e1286abe89c5cc61beb76c3b74910502b43ef936220f144452a117e2dbb9b262a038305e0e
                    else
                      0xdc710025a6db874e23b020d9b59c0dd49a5029c17871520244ce2a5b2ce1d154abdb0aab033554263ca6aea08a40549700162845cf5e1d148c7426e0ef5e855ccb1a8059193141f93596e71218820af7d542382e6c71bb651c2e13415c686129d66c40d18906adb3220800c66728dabeb09cb135d5158cb1e878458e9320b832b30fe00054295c6476e95030e94b7187e59ba0ec64fa5294442e02a4e14944833f458002c4545bb57c582264675727647063e5c4d12d8004fa506520b0f96153b382c38c04fc59e0e5877d453d50448dd8b0483814c5ccd8150cd1e64207b898f993b1754c8416a9b55373de432361a0b23146377ecd9bb8b292da58a58d55efc9152961e5340c1b19166a818046c608709432e3f61660447d301817d8d07ce1947a04dad07205aa04245548b3389cd0ea0dafb730e81b0c96c9b6cab997e165ad907981aba90d3b2d525da29086b60ea6daa36a5484
              else
                if c < 2 then
                  if c < 1 then
                    0xbde5b7288d35b96cb5bc13c9bc817559f0955f96862f053c108dac4a25dbbac2490a5d16abd1519eb3acfab11b162e29106e7d7735e72d2d147c1029ad32ae94e9a4075b41b510339a26d02bbb4d0a544ae914034d5ce7d80d803a6665398320083850a945a664904b0cfdf4c35cb32c74554a23d2c7a508850a2326cc40ec1dd4a5440baee969b150d2af18de05f600830a0c514998f780c0974e7a698b55973c4d13b468e23a9730b58285672a3874409585e158147229422d92bd04a2dc88562135906ea372c8554b80a2b4e7a4aaacb33d4d93d4e74f1125f200a64ad9881053322e481a3c4c7900ad1e9d0b4a6a797414a26b7d13e9b18631a102db9465910fab290227015499494411f1ce92a905264dcb2f1b543611fca5175a5a650c15c1f345205d425372d20d600e60d3b0a090bf52712da77449d744f275b123d812aa8951984b1d83433c0438f45813815e29c54bdf9e
                  else
                    0x787d54658499112a0885561adc4292e5c05164d92aac027927240c6b689d91cb4126b8344459b0cea98625b251e885cfb96829588bddc780ea64b1e7045d0664aafb0f0c5b5d156d232617932c946b07e891537e7981c3809230251a2336b6908d8721126605e6b54f4e233b97648f833574158ece129afc4b818043af26d834051196871c85937003c12d4090254af4ec90222830f296981b22ceeb98685fba7cbd02f4b66b8f244615a136e5ce8ad2c255880f36642a2217b3692f448c7b935423d9b80159c17684df9604a116685db9352c953501081a52caa8936aaf154ee0e0aa456381a6593a0372d0ddb6bcbc9c0deccebc3e7853a626ae4354d899675f1e18993bc92ea9b71c7d69e58c2d53595d3be864c36040e598b62e46493d742ba314862856e53906e6875d8c990261c759b990e919f4b7de275f02e2e3459ea8af606bf187270a5929d266039300b734f88264a6ba
                else
                  if c < 3 then
                    0x1555ca83809db951dd68d6d7114130adb080e743b50ebd4b074b39402971d0769e406615c1e3379bb090691848cc8d2d2848b03bb367021f0ccb84cf93bc3c916008f7c14906d6f4f9b606160a4c18e1ec1c3bbc4a1179abdd165c7ef1c621d82e8d20ac1bafa3a84e898310cd163a1581ecc6e782440725817b8fe09438465b50e69a096a391031969bbc8ce82d60714083241ed516d49284454a95b2695589b75275214aad41be493d96e1115632a242f7aca243b0cdfa15ce9fa528aaccabac08899edc4d9ba9a44c0182e9e3f1abc8af0a54d7e9c84182f28ae7330c3b72359b93a9d592bac61867891b472b2d0af3a553bc24c65c01cca1cd9e329a8970d600222e58ea179ecb06859cd48e5c191a1de29a8e5ccd9419edd8f12541a01a7d030ba8da86ec63212b67ab733913744ba5a40c790a47e89283383298a9d612c7b524a482eae4488092e3a7e9600278f2b291ec9ee0
                  else
                    0x121b2c7efc79f649298c5c5c0cb341e44d598149f42307001009107b6d848a8cc9a0a0d12a4f7e282256d54b2e2f3dabf54eeb0164f9e53768d69c604ce0002aa5431e157df2540a932285a2c6d61f425129088b84db33476a4974e38e1a62b0f0132b650e0a62b833f020bc3f6dc0a404dcbe812948e313ae1c4c7ed5b802284aa9556bc197d804b0685398b42857593c64b704a9c8af22e2407666a769688bf450d5475464b94b75228e053aec678fa0c57c54999bf2154d8cfe980743d11c430619a4cd975d9ebd90d86309b13c44094981ec454366cbc26e508150f6f09a0eef5e024dbb91d3c346ba6ae2a442b04645640572d62a4a5f54442b839e173264fdd9028bc1bf65ab2895a0592a2691e1c025d67eac311805452db434bb856d1e9d3f55b577b6ec177a09b4610924348d581b852518302ed2bb3426a75192e081d2d590a62ca2749b30cf1386e26e0aaa9da3b0c28db
            else
              if b < 7 then
                if c < 1 then
                  0x1f2b2088d01881022bb34f0301166b5a172e956667cb51634ced680ae29650664b03f5ead9871482d236952e3488b9422664be6035b609afad2ba2ca3b60382e189022d1b9a68ec5872549a6caddc088f5d85bb3524d892a5df20d144b4439c3b3708ebf3cad9d88a80bb8382aad6622c9821e6272873520d21602c1c1746add8d4ed60bc1818ba90703bb534e36892ad9ea13af0750082aebb51487056572b50a5ee06e95abbb068a534c62dac261c1b0bd45ec68009dc6a078b1a8d0c8a95e15313a22260940f5daa7a7832aad16e517911c8d0b4ecaa28f19d6469044a42f19b2a5329acb98145b1f384cf09345a72ae0c33272d7c23af4f8a496daa32e41daa129a8a494d911a70b48a356153bdbc7102a8860ecd9e4a6a57c9eea8545518e30f544a38dc41d5e3ccc7b8fc8137b0dcd59855ec70954bcd90c44bb3c6d8a97f49c435500e864f3012e0e91cd082d2d5c1818300
                else
                  if c < 2 then
                    0x14ac5cb92e357be291b7a6ca08346a51b86b0941f9d56d1b189694b3655cbf6c31c18743859c6120ad402eda06742132b1641b1d2932e166c26857581528cbc95cd96ccc132144a5326ec27ca7a75b197425302beccd5b621c02a7821ba482f8e2e04859231c011a242aebcc283cd8610283be19356b460926d5097adaf5091f078a2009ca95a29d7e6e1bc034d40e260998b5ac48e02f7ded872d11b6090d3042b0868fbf651371871bd64720639908253220fae5a98256075442a8a6ed8e3b5b4868ea271d829aed4c753020815f49a4195091ae431e119a345185bb00fb9096e31196254ce917d68c6a352b69c2889c604db1ba8805964739b252f06bc50ed45dd90aca400b4858492459aea6d50817cb5e10ae025aead5a526a2dcc1f8a4d8581ea6eae109d013b64cc519a9a89e44bac5c7a8e752593422d7e65edab480e516c01257b45a9a0377ee5624dea54365258f0d7a3a9
                  else
                    0x10e2608af215db66edb80d82fa58f5d2454c8014da8bd14438c653578d2e2272160884ad5e31a80d61008fcab3c089dcea73e5464e21fd72e5d3ad8aaec4f731d1194a25bb3a6ce29bbb69ea9b021bc3ae3d24614c82cdab55ba69b749dcb6a4d2842966cb8cdc69c256d59ba17a0e00a4608eae75f9f88a2c330a98c3f08a49978f5102b3a902089668fc37ee4b261e8d6bb54d9c58b0060313008a9931787a11970f3d72f25ad1b25ac78ee44c0b13a260315212c729660624b515b5a9c7c85f2c55c861a4db6d70d34791c216a51d944949ea2f622822820be315b511b3587223ba10e5d5209816b425253008256f1f71383c60048f3f14e1add5e651d69046d1102348c4b659017a60cb0e5f0215a48b0fc2ae284ab112651258f849a215cee08e989c3822e251538292458587111571ab74a7a4024f829ac05582d64081d2a8e10f839ae01b4b80a5ad16028db8432f81977961d
              else
                if b < 8 then
                  if c < 1 then
                    0x50e338c8a24eb6829b968156dd4e858593e061a3937875800ca6bb16e49b61b4ce325f708498052b349096b256f02a498e7ee313555d8e44c0e2f1458cc86d78ca62d4ada102c28bea732fbd663545aa2f8aa39cf9f37a947039768a739713c89200f9e2d8174cd470a41ad9c8d5ba0578d105f680a5b75e0ad1149d8d7ef24a713609c7c0f1d53874290e628e9c13afaacaa0b19a1a07704b5a4c11e36960408932dba8c3229f95060ceaa959c86c3894a4c5c00bbac1c92712a4c59a090608636f27a650f943920e104e66a5d1e9874e8b25bd753146b94b79d8147662c144e2b182a11dc77442abe8898f321858ba26328c4e4f06d40208e03ea4640564f6da567efce240c0cfdb130d3a40e158a37858a588e6d7d3211ad2f196cd97573ed47925539c46d071f188a9051582e5fa62c13f056905c2a9a2887c95f16b009adf588a10f2f36d250d555ac912df8234a9397b60a1be
                  else
                    0xae9149f1a92f46a81c1805559ab4fc5519c6c1c814980929a30349b03543cba25b48052dd4034d569a34106606312fd1689105a5312299133d84a2a8dbb63a11646ba3084fa530a85876ac8b5d584ab96857074d74e1f62a1a5966d903e7f2adb6ba093d18d6cf0c78ad83d4d193307968fa7551a744a815ed87f58d908c015b9245442d30d6a8834d1747b69c8582b48ad2a576a5ac06230434f068bb6c87dc3c517b312305b99178689ab22a807ceadb9b2ac30014f4bccaf064007ad04853a39194b3245249c302b24b5d2ac4492707b1628306ef29d3649c259bd18a170eba38b7c811115b5a41cba18da28c7468c0ac5d346255e03a270e1504593c6203ce9462443d0a08af9013547b7b26605e9d6e49752cdb3568dcf376d063a64802625a53ebba3c1ac35657cc83817121903208c300069c7435cb44705a5d39f462812ee14a776311a250c92a474fcac66c967286f72642
                else
                  0xedb2eb9352485d4c7be56e492312308225ab9130a936d8a92c609a824e833376e9ce346d0d43a12724a721c0740fc8a18c74e0a0f061946a1224ea882b9c184591872c09565aee4a85e8419a7d493b310d46ab850e396843c5c9309f00f2782115aef080d3d797831c850d418fed3d020e4c6134d59598d4b13488c39bb60e7c9296cea94f61598a3687aeb01453994b26c26910d9162a034f24703b3a2600314f041145a2d3972b18d93345e022789850a1876fc56846a48049d4966734fb670d6fb53ccd6178c40e9ba51620f211498abe85fbd4cd44845b02a1da212ad9bafa69f80d0b21a718e1c6e06ece852219db01445786f16c5ae2a7237618bb472f82bb46c010f705edab4ae12089e3a9cea6287dc9a8c714897cd875b51acea319bb452e6d368b2d2313210129026ead097546549b5de3eb0e01d64169591c0c2031aef8b10388ef3b723a1ab314a9a81c4274ab0bc2d2
        else
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x81404a71d7471115dd9164daba7b25fa03056ab70a18ec6bf2a12a832914f0a99bdc9d401be76764bfbd6079d88ba437a0263955a6c1b12c9ca9a03540df4b6dc195e205455ce4b36a0266bcba1dc58023e310447c98c5e75d4e417928060e978c7010d90730849a30f815b2b20d06b449460074401d06cd595442eca44efc8b2aeea71f9edab1f44e41be093ef8e2edc98fa2e49d4c11c5b09cd97093e78f2e9aa142ba0f2f310419b99b85e09f8f3c52110a444234d685789566595830edd04b54170ee4d42392d55600baa5f45304d11a58e1a1084b390a86926186c2a7762c9b4911a12d26984c9ac084bea22a3bc9f6a14b3779740aa5dc302c42d1b851c1c54d2ad2a415ce84bb42dba88c5985b6dcd2245554482d0873a477cd352d341b33a80c1808d1387202a79a496c2266630bc545057521c3a9af36f04d35e4f007b042a546a01a994a66c427c660da04b1b884136301
                    else
                      0xe61924f3921d00bd3a258691589ea0d996765140ad3d3d300cc9d3aed298482e43aa601c4b2a12125d3aa44ca653dadc04746559cf5baf077553f9110b255cc5b9da645c015918e41a4d4c118e31fc9b80c8898211fc08806b0410a884ea768faa4329530b94189d04d54200f5e12f58147939ea29837534982322e1ad033e203b0c223664a9bab26b2e536cc6cbb55696c89f2cbc5909c8cf3295fc6b4f05a5450159711529955d3692c1b496810a2651a06922b3583db4ca8318467cde991665cc833d3a6985e7029c042641d6248e3d42b288d9166a95994dee05d2e2557eb80240e7911a0a1c6032b38fd4856a0a036c0a536c68a26a264f399ad9425bcfd9db5f1de52b6a07bd82d1a9f6ed16ce06890174a19c93badd5c1188cdc63f760ad0f02735894c52aa2060c62ed93df815228112163c74a14e0fb16ca3718369ac68e161f16057397ebe4dd26f12afa56a0beb0ce621
                  else
                    if c < 3 then
                      0x56b43f49e256d15a935339f8e902ca1613783dc252e6182a107cfb8c98d612e1d2a213e4581c919b6a11ac99ae765819cda68a46806953102c0aa578f957f41f12c0f279808b6caf582523b9910b903674dd96af6cb368f2ada7730c161100ca0832d8d7307eae01489dcf94fccb6157a0d5934d68e6956c3ea87270fb71882a0f7281b5a7515534a534c4572508902c5c75ee8d2cb8c62397a9e9966ead14c651299c5e5e7dc74e68aa98b13c45f5dfc162a0f5a46c000d38948a2be4c7b01a855266c9651f827292d362d4959a881d73d1dfde7f2929b1ebc85e5b78bb68e7d731b4e6e897a0e02b940ac856b3e7cba72dea3bd189c57f14a3512da78448ee91f8969ea456bc0ad3a7dbb53854b2c28e2da584dd0d38765947980ae57bc6ca5e1b52fad5a34a95a34d9ce2a9154c098253570adc3976cd8437f1caa525284407b66859572b00198204d48c247a3584d445a905f84
                    else
                      0x1666a90136830a32d8a9ab79a244414f985a0eb8832f04d712bc79c3a414261abd180a42070d369085fb951d1028044823efe9303348d0aa69992b1ea9bd30614e904f5e32d64218c98e0502f3e94dd13769fb78d5de55715aa194e685224f1cda1940ed893e98a45bb00a5d040e6c68e817604569bd4a661aa86506344a3065077a6d85916a27412448b860d5de47609d5054b612d84e89c11ae9a22962824c61c7c595266133992e1cbc52c10447216f2f41588d455547ab723d92c672a031949d8be54945122b6974ca6d06abac106117e2235f96f23b582023c377762bf7cb11db9b48e3b0609ca196c1a226334edb20943b5a4bdf312e799ab7cc289722b08ab3f14fb09d513d6521409f089d685b680daf54b58940d6134526595af215295d26d90c8c10db8ea64cac32f0952a98c5b34726efdf6b45fcd5a894c55724ea30c689a8a02e28b595d6b7306cb982e2c51d14c850d
                else
                  if c < 6 then
                    if c < 5 then
                      0x95d9ea32a65e1d35ad942493811e61a5bba40029474ef180e16e93750592d78445c3a4e5ccc8c9104bb80d1b41549bc0bc6008566f47a9243958b9af8c0f0ca0f3a886da0e3cc638e1acde8830cdd15bf45c9d605c05a1f113551378e5347307b03cfd3591a3d12e6e5abab3af81384ea268420491595f7218bb0d8e0ca2629baa218b9e446a5a012ed10d89495451eeed1e810cbc2209c1cd98e97cf0c92a2806d50a4411165d51315160e753c6aef4d9472bd9805a0e4367d28b17355da587342cdf35626a06a25bc65124b56690893f2a3840f4c3252cbc6c15138003173f26a867230dc19c06b1203668ba2872083790184e813ddd71f7ef41b8edabe8e5ce04087891f4cf4c5c72225c484f94c1acc60b70c09c4260f9c1a9510d394efaa893d28626a062456aa153cb8b7c0c32c88a8590c01043934f558f166275d4132c9812c37485e28b5016917467ee3da8eeb3b074078b
                    else
                      0x16ec31a0eef56b509a5c8e04938366d5c888265b94eea5271372c166e02a9112856373ef270c76b8aa66495fbe36d25526512e5d8682e17c1800bd2224d88a09d43f18c9012089cca1a40da047c6248f5b5da2c0f82a9c530e33e68b45d37b7521c72ca45a12b4e067b6afdd14892baae1e959442e8ac9d1e22a989ef27937ef110d489ba288d1503a3ea2cb74e04bbe55c0b000cc84b4a655a7b26dbe0086bb756bcddf6c686404eecb2c8c9abbf9571a9c675ae534129ac9a705ac66361bcdb75c99253119436ca61c75f6d4cd620d8870ecc83a121592d00f2ebdab15fcd5419a09560183a60bdfb69926f2e7f0d21b58d1a3ab649d17a65b059227a04c19161b376be33f04cd0189d795df3a10926bae4913ae9e28c69606c56e0e00ca704842121832eb496da4a0e0ea640170048356981befc2512d2c9d7225da4ca09ead27972a00b405e5e02821bd988010668ea2981f4562b
                  else
                    if c < 7 then
                      0x8df8618feb33ac5cbc596a15ddbe044d89369f4452f0d4e6a1a30abb151012c80ede5442cb9b2cc6b5a6e122470e1a304880acb573ea9097417d26b18dad18d63109d44f18b46a1b4a9109e08abee94a0caecf0b76d8d71569a2bc7305e334d8163809cc035243d872d132f2b6030d4d0624b562d1aca8142010b3d60b8add68b3c5d4cd78881200162caf9f3069198420bec0861dd10794049b650cb5555032355dbdb2261c200efda2e9655a9397054e0635c24095650c6890e73b85702520a8d723aac04579646fdf2c9880fbd1c7cfa12690d122d5a836851b8ac78e9f496cfbb662cad648166ce6502436b945a39be91a2198d4245307588e0675b3868496a09230bbc48756b0bf527442f4ee3664e9d50826ed0130e1aa65d310b2566c1060e29c8a816a456b94cc0d723e1602f4e7271a42ec55d7e2d792dd505052ec33933aedd912164a198098c115468c6ae012c0a3c086
                    else
                      0x9a18797ae04a534fb90d603d9ba6eb596ae4d3581286ba02bebcc6058aa006fabc9aa1c7a5337e0a9b0519b0808673bb2d2fb8b6a6fca5a791d9a15a718ab144dd548094a38de2c06639b004c1cfdd62713b21cfcd1fbeaae1b62da3cbc05de8c0e99098be26b86b4c44b60cc1d96b7493054c7aecc4ca2c0c033da4a48c5b58b0ad1bdbeb1f940c0ad2aaca4c3a9e86143aa56313b0ca0a3b011e87793c1c026ec084306078dbd08bd1580a9a34445d8c0eddf0189118d8784ec9514eab5e4f407c5691c00272998857e106892550ed524323915b3cfb79241bb3ac3e41b3ee271056cc40a90197da5490605403c0c51924433854d24232f27090244e434f3c93f2b50c2ea2f8ca260793ad1ab518e58d9b2ca34cf58bc9dd887f26f5014a8fbc3a6a9a03150089793061b4e18b22b605d32575e6d77cd13144d38f17a0042cb3ec41bc20961bf66b6f4f2cd6b928064acba802797
              else
                if c < 3 then
                  if c < 1 then
                    0x353aa801d82709591b22cb9eca7e544b8513d732847ed2a5c1a60f80ced5c88ec9c078b9c3658825dca0b919dba2e8d3bcd0f3443380b89372a5a0cee3a4488409536f54990e51e46730e7215d1419018f19ca9679918420a80a06b813c910522a947d82a061a75bbc3c7165e16bae62b9c4f7ed8e459515288129afae1a56c557212813993518c8815941c0e4e1c807e9349405f8d1ae832d284e3ce2330419b4299471f7091a8436dd5225dd0f4b217c63f4dfc840269a98575e17157231244f0405bcf66b236fa7c60aad9b2a4a1c9e424485f54a8a049059d8fa66a7a07a785c95a0c5babc860999f2ee0008c949a4cbe2124d597a506e17d2b024d39b15e4cc429148c40b8b02487934caa517165e49e572346f4bb50a93a5ea958c4d5e9c15ab56ce22493143601f91321e6c9201cb4f1f3ee31a331f106731fc3a90513c986936085229b15c7248746ec0804ce03b35261346
                  else
                    if c < 2 then
                      0xd07600e96596b29e69184de0c623305d4a3725c41c0229608c42870eb05557ebadc07adef080879d1b6ef8136107c454168df43652c0a08a2280e3e8942b6b79c806f3ab88bb54d5995360ab88c4fa1293c7968284c285a4f00e891c58d5ccc4507d1d9b93710453062a1d21cd2653412e54684ba75760261203d6ae039e514aa7b02a517202dcd10f4f9d452c95c4c18dbb9f0a01f52f60583e941960e52e9e41397d8974d423664c10e1b38343a44a8d8b4199d43e997385131a4e5b351059044a0c8d3575f21182808975ed8a2fd196956c1246c2ad5b84a13562a1d0272f51f0a84b22cf6401d9a596a8c81d19ba89e46d4a8926b1aa15ea895c9e6a76b24d1523664b63b8289da56e713aaac19c12aa78286644ad0181d51788013ba0d45982a2243f6a420cd755998c144cea560bc7a48f2ca980c552d4145c130385c02f186af5066b98ca6eb9b44967c61cb4700d12e7d61d
                    else
                      0xccb292d0835178ad125615900cc0100c264a5c55c0be4c980a93a3748080da63e6377091e3e3f54020b528ebc8628e60297248d6906cce46427cf9a44d866e94f2cb93aaaf47049252368e860e09e579f22518211ac10a21e85caada91754254011c7dd4a3c48ecb56a24472438201a00892caa10eae2e344c5b55a55ec0a033a4380123603c09cac31402893d21b18111459a166a352de7cb0a2e01c8d494936aca3ac2aef0394e5a02b32b28a0a4ddecfad3ae3c4b494a8656ae085f3a8351f311c938ee9537f4e1a42d487ad17740490ae0e9c6069a0040eee23b41c9cc8a5ea244ab1b203a2992c790ee952c6125a4118f8970f45205b4cf0d11645ca7880943a68c74f646ed0c2aa554c3274149322038bacc475a1d788503b02c0716d5a8a0e28b2452aa61030f1953ae107afaf3f03058e2297069935e42bc21aa506cd72b34c07a6daac55291fdd5248d8c007dddb9b3eda2
                else
                  if c < 5 then
                    if c < 4 then
                      0x15c8488d68c45176253800fd6c28b153848404b9fbc19b11162880c7c7191f35794de225ccc58a7480347596b8813ae276c412a12d02a8aa2687d9a74cb23a41d42f164f0237411e55b26894a4425f4432dcf0152122141ec94d58291caa5c159af7eb5eb2240ad9372708c210023343d82e15bada0a25a4559f2ae67247ef90df94b6d8db721ed657725caa84145a4d44348b20443faed66ae00e9621544de21796efa339816d38662ed260d0cc594508dc824a190445985278b014608727cd711c0aeb0585994082a541a520bbbd4c81a8ed41a540f018336bc7372b2d50a83106cfb6fc3de224de83b6f2c3e2e80f4118d9a302ee93aaba55f943c12e1f2f207455548012ae618480e5ed3568a1a875854ebe40f8611a4467012ebc9cd5b72092bb3c1b1ad41430955883d9f1c695052632d7e21bd3a6848503f39e575c76530889e84b088451c7431ada0cce0b9609e83d6ac411f
                    else
                      0x1061bc78a099e938272e2d6abc9bd7eedd177464e7d1d9600520b193c6a01f086c546476cb005474e29a0428da2b7d635a6d0d4ba2d82c0552acaf833144bc13b059a54e188a4b8b1e515e5872b3e00a8ab47304d0d6bf06f26452006ca71e6c1d96b6d3ab6ac919976fd7d83e450417666fc00ea1c53a172dd20a6908f9afc7de594c842b542ab4a51c5852474bd91091b41a4baf5289755807375902a149c4b22f264d3781ca2852442752540be51204057301a0c4775781417118e2a95ecf72155da965a59f4cdd1171adae0690396cdbaeaf12588ee9d1a6af2583700b411386231f0a4473f5d89e0c20ec08e7d0acbf808bd354a01130848d9212de039d34f054e0e443982478f63424b079586c092b65246aae3963e018c1578005e0b3695c908114d73258010ebd88082cda91281a6ca7ceddb69d7e24ea74eb3f6895bd459062b1047859e38bd01446504d0545cb327d0a397
                  else
                    if c < 6 then
                      0x17c5465d79e3c53018888c0ad414b1865f6ab68d24f42601b25c7296e6ad55b00ad512976a42831675313004518a6ec36562cf8a6f3d32c0a05b49ac6a9395c3014c1c365d1a8452b7a230a4a72a26a3a23e10a34ce03d9340a1b1d2ae1d82c23a5ac065a65494a0d812e2978e0a35c74b88b31941c0b8caaf9a8e9ce2c3f2c1129a0a80f5cdd99f720ecbfb96d09f03540096c10350a13dc34c14599490844bb78f15294046ea6101e44f0e60019a4a061eb54d9ddb93cc5f277dcaf6b5430b20022b57e94747242829abebd413b6e8110897d9c604141505f548aba646e334c756c482edab85e99194ac1d70aa571bd120e08c90b825348e9062c4d0db42a2215b527648ba34d56270541a245ae8f5a2c74a5280f5b1030adad5be8e5d6957401530bd82c8b3422538e8f3e3d7a738ab14f81ba1ef12566d29f1f224d8b0044964940549593045a3ef2abb2b68659613e8cd92e658b
                    else
                      0xa90c263048e04216dc67c7990e050cc5cb4d1b9e8a55a5bb6441a6acddd8c6371612514e18b117c6d0260028fa1513e06d5141e060abafab4a8151b389bb78fe09d81044434a8529da00674bc10218f360993db018cbf82e46822e9a02a94aea119c1df3eb906c0fa6e4e525e896926a10cbca0e644c8e5df8196d25d27122142795a4c8320e313066e4336a5dcc342dc23639208098a9c13b0d2912b121ee3ea881b517ae8023ac99c14293aa904868e3b14dc99f9679b98c0d409b96e661328dc6c00a6423f3860c1a974a70a88adb5e3ccc759b8a010da8cef8ea229aaf4c9dcbb7641bb5876a79eb026b0a5a722199c887821c7654fa0459375ed558f20aa93fb219bd726317c6194e755a1191421aa1f065d2c523464ad4f5466323aaaefb12ab1c45457c30122af0402c0a0d5a1108d090500bf30b98d338748416e91a2f2c72f2760149c1c064254baae21776992c4b4e8647
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x24f110256a3b66ff03b270e7bb94add117aa82b84c21311222c1b11076aa1a6b0751106d154388cfaf67612df8c69c5cbc19639285030d2d354881904b38bf752910ac8bce3d118488cb1a2f6f6cddb126ada5af013d84644ec582f68961ac13027ee95a43c9d30122a5484a884f8a0f457aa08d18d798582b811106019ea97d63a70b318f18a02850e69db442bb67f51fb75f425cb7b212b68a705da00528924a8168c54c4d996d6e4986f35f0c94b0da3083439ca15e822104e020003adcda93165e20ad3db14199ba6b41544bb289880af9b9b8780e2c0f1a4154a19013642cab182ea8c251497455d1dcd117512b02b49ebe8d74aab8ad105c7630cb042b90b99e087b5af091c03f228295849f50ac1ef4b5d29d3fa4000a352f15ada31612aba680b02736ba1629db503c3160fa1155970820185b2d6d3738347544a2185d648e6b880c970730f5b117106db7bccc8c9b81c734
                  else
                    if c < 2 then
                      0x105c32ab180d0992d1bd9ec49c2af4df9525563cb744dbb6827aae046358c1bd11611b89a451064a9d599790ca9b1aead7e517551f6d9347ec521c6ce16128f6c8d0112544094f53ae5ee511f0a2a38e8764f2332cdb9d3780fad66327568c8e18158305b492d6c2a55706be7b7d50b0a10c8c62fac190924a439d39edaa7428349c96ccd482629caaf6c5284d4085964a251753c919090578abb0d7a24b39d4d375c748211ed03a5466280c26bbabc5af077c4d818a67f011b84a1a8a4a89c636a8fa73e364219aa25d7b0993ac245af3c30b525a3a2190b34ac8cf8918b03ad3495d6b42ccd42e508440e99523ae87c7bc6224aaad9322b291ea08d4993a7ce4088880afa446d511e42c1e198ce2bd6a5815456abe14d251608b707dfbe0a86da32a45a0e4380741305484a0f295bf568595694fa9518b2a43e1c6cb279cecb9e4246c9228fa7a2a28c549bd0c3832c5df539b14c26
                    else
                      0x17a53b4804f314611e3a7a3ad0f26bde46407a51a0739cc416016a3b641540153471a01608a8570ae6066ae1498e0499d58520a370a9ed0ba799114e2968d482e791370429a8b5ac2992be4197c46a8d48013c758c5dbd355f0137825144b885e99702591318285192914cc677153d14a39bc4372432906a22d5645c33e6aacad1a26181c4b00d124aef0516d588336d7a8b67001ba48ec93526f7168d5528532134478944a4938983ddcc9c85042a554901bd81445ace49aa16c9ca4bc4c88f926eab1767e0d416e832e9b025078a05c577edc61702b2cbd19813de3f7eb9c0b0d5d0ae3880b695e4a0b89ed957250d4614b0793b06a3af281a2b48c19a9c1a29e963d267df9152d90ac3ca4b3af6b0b0816cd99129540bad63d08e05bdb427084c2ec568d8691f8ac140c851d31c17185e927b7243d8bf7d0982c6490228f4c2f106a0150825c583f14d32b6e12bd0090e3820f5b83
                else
                  if c < 4 then
                    0x60d289d3a2c2ad81c0d0d126c5163194656cac17bc9e2a722d5a236ca83399f5665b85013caac2ea2b9025e1592065cf5433034bd3ec1c3a1e52aa632e58021db885d2edc284caac08e98c981c444070e82cb732e0388bc3f02f84ba9a752380bcbe3283e072998b6c51c52347140e603ed217e31d4954cdf823eed84e2d0dedb1945d4aa69465a4609eb95b46fbfb53e2ca5035b22a00acd12430e16c00dda48ee6e8f7a0dc940232cbf9865cca4b6831804c9fd6c04cf45bb2e9215c56db65335a13402cd9d364a4879e705a144f0e32c00069224a283c7b5452e0258ca0a24ad3b0cc4e4c3a116c25a5e59e6332739bd4588c0e9ae4c142c5467500508aaf0b4f5d453cc3d667d1733cac41e68eb16b688dab40e1bc454ef944ebeadba164c0f80fc7c8601b04bb2adeb1b2495298cee4902b7a105069eea96ab6c05509eb1c8c2173030cc1b87f5658bac5e13500125c19f4113d
                  else
                    if c < 5 then
                      0xf2723617e14f392ab0422bd0a684a9da8387909eaf291ddb491f2f2b2e4851c8499174b874a5669523834de48369e489aa17057b71294616be5a63c0e32c48220df4062f505092ddb11307938212b9a594ddd02a746867f7921d7b1ece03c388a6788d2d6440120d346c12b4c607133374e1b11705228a320ceb45060ca0494d5070decb8119fd418065d8214944294308998206b34b220faa188572f177ab8676c4b2c4874d9400e271d184ab02bd7d2a33656d8f38d0a3b22ce38a70181bd90b1b6042e2e052a58f3a6b623266e8951398f24b98a44944331d7d46452d2d853cf110406d83a3043428122f962c667609278f9e7eb405b86fa79f643a75e28de8964ca813a88b8ea48c9ea39543493e094628f6ea1ea00979c2b170aeda4b1684aa4da3d33ed92a44d2e4a116f6a1db5723ba013120b6aae31493441be9942c33ac691b952e6fbab2482ac029da406d54fda3c51a41
                    else
                      0xacccd335c6db4d4c1d58a2a2357b5cea2742d1296c1ccdda4b2c82a69c8bb50f4885a6d67dd485a5aaa0fc60a9cd5dc8752cc292af605a761a5b2773532a668589d2a9c816772af5203708a32ed9d465d24d0ebe5f03e0ac6a8dab0578b0761bb7b06a737a96ee22026ee3982bd391285d0900461aa868a6fb9582694c7c6daa208e59c0637272694620c2a8c512b5a36c331f706c27711a46067110c4154a986014ac6a47acbb2b2959624a26384284ed60ac988b208c123a6863dd3af9222a12d63612093d83c7a2066a4210ab32653399662182459f2a8f0e3a4b87862a35316821548c80aa82d9596a0c9706b1b22b4d9da484a9d9418f835da8291497c62a983a71d3f477923f38a628c3e60ddf2302d8c9f6292b4960ec46b74cb6c0e426098b58a37685c21a312652008951d9a917311e2c84d6236192761539b5d66e535e5d383606148863462832c7a5b4385d09d2ac45c4
              else
                if c < 2 then
                  if c < 1 then
                    0x9688cc14d45326be90ababa5d95115eca44248a0b84a684708281cb0e1b01633a03d781e45f60a9c079b6db2c9b22054a615eb2765ec80129574f5a71b571e200cb50823315e7059f9c38aae6f5e85385487c850468cf8350adb3ee0cda234869fbe0cdc77e78fdd9c5ac29b4105b839291d6860510486defa1a2610c0bf516a05e8e53c8235427c0f289f5c495d0107219f0afa6cc32cd1d7953c29172225a0ae687b39c52c23848049e6278f159a22c98780e856953059e3641e58853a6bc08ce21778ad1542f0ecd68b50c36270a72a8e0ec034280ac7422475d205b013a0f539ec0b958c78556db665ecc72f26838782429eaf69c0eab09d156042ad1a0b6a503c86ede2039d830b0c1aaa6ce2d98470b872b3e9286316f047a70d5145108d93b4a1b85e15c416ed97557ecd9bc3878c8146397953c7cc4aaef45894ab8a2720ac317aafdb2ea7358581f4543096560376b22c2e
                  else
                    0x1019b3407521fb5266486ed22888c94cd69cc06c28738c4b30b4e5b1d51bc214992db78648c0212e1937c851c965653274256aca28284ddb8ced39aa2d4df94d1429ae198a962b5ddc3268ccb5ce858d2711d58a568938955ddd97e9534394168914728cbb66189992b4cf9442dd139481dcc58a3efc34d36545aa0f03fb8088a8234f04ea0d8b476b5a91c6eadf5d1302c208909bc81b5440fc16d0d83461c56a8268186caa6d98a182af743ad183b6ec5d0a46fa0b93e0306e564b553752bc650d23b5752e8587542c078d60c330c98b62b68f31ba6439887468db389e9a0b8859dd7c74b608d286a6af2069a4082ad543345475072c418c6de5538e52bc74d934d1d7e00a471548b3092604aede04f253c727600ad3e690490c943c2b87460f1022882d68486b063ef9add46d095f9c9002c433604b1ef2188a63d2508ace31f60ce5a46b81d1e334d35d9f7c702507a254717d1a5
                else
                  if c < 3 then
                    0x179c5c56d65212e855d102acf475a802255b2a5b96d02a27ad25bdb3f4884d8a1962b6cb2fabaa8a59b9d4655eb770d254ac59d67f2118a48f45b534863934ab1b9e9729c874136f0f74d298d015e62359441ce8547006276a65c173cfbc66a1c2e9c123500981b4458e5b129aaae55642a7bcb465e518af874f61752443c4ac9856ac4cd007030b96b840864186dc48b0e8c651624a856079d2d7edb900e620140881225d822441efd1209218390972e9036b6a62152543583e164d0003094b914015650f84b190d933128288953b1d098b44a61b3a7e4b586055b86ec4c0f2f155002c65b37205e4db1a755198f1263c1a96ed5b2468447080f12280de0ab31d7dfb6c41099600c027ef9f261820a1d1936eba3f8093380120c194b9b8a607a5b74cae6a04f2f0583662ebb47165851a2abb9a11e9d4a62974348351042eaedbb552248914060ce066b056237e1578b26a2e995c9c7
                  else
                    if c < 4 then
                      0x8a15d9d1603f9acab37ad4e1216f164972826f5f245d7a972713dc706e987484dc4f5c2da8d169253249445603ae982b62901bf000625bb895c55be622cb3d66a00626648360b160c16a925b6afe7ad19384c8ba885de1e948377b228029c36db9a6cead51149c5e792e7603d7c5a8634e5d10b1a9507346f93bed50449b8022d1f3a51e85487250c046b5534899aa83aa0a8c6e30b14d00db1b687181004cdc485551a32b83002381418b90cc073c2e1885eaac2b82b57ae92b47152b123305f51e9496012805cb4606523a2dcbc4199315313942a31d23b3298da4b45d2b4c450bf12c95d6a6516b64464386b252c2f4ec104eace20cd175d109284a18a3f1d6bc7316ad01c188836a3a7132060bc720902d17282b3690613c86c530381862e395ab8fd174915266e2015776a082a5d6ea203221fc354c6f3f1920f4c2868793c0edc4d952e6b6a8728499d22791bd1442c768c71b
                    else
                      0x3ead6be546395c8065bb4813a5b4b973958606a79d7ad580ad06adbe3e8cd7a22cca76de0994f0505f935444954b940b53180234c39293b156d1c9cee98b4a113b0066da4c8eb573856ad6d3106d9ab08b853536523517c04d805b5151a86963385a400162222bb016a2c213c1054542970569c04148c1256c5a0c4ab34a1d6ae947c7be02aa0933ee8db3bec91908276eba7e947020c0179524628c816c11b4b78184d02dcadf511148f09426104c0420e62e0387bd527d298c29013495009871c994b83646060b4dcc354519d4f30c4e3b21edf854450ab0608c9912214820851b07ec0e8452ccd9d0e620cc4afec997942158297ec924f5efd64546b9d8ae10d3ab5ce4f30a26b4857434a50bd5014e4d0955c6c04f4691d9c546878416e093e56986c362c41be57310213e51b13aad1b4312d089f6652a576a14c046a509324c46d5346808089b64429b09d42298a5846047432d
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0xcdf00073e0193ee0f213a06c16a6f800296023148360cd4a0b28d083466c3c17a24549080202d686e02a1ae220e0019e6761dd7bd388bb4a4ef5c1d707373505e528e1275e667ad5b6730c12656d29f84270342f25713369e4c80a620c8b97ae966889c1fa91efa076269a43b6923530757d9522860f003543226c210fc039bad1609d337295502a83ddcb7f2c1d12b5e13f62329df4320f8158b12c75a6c321270c556a602f3414d59561c20901ad30f3abb78a9ea2c0ea44ed679c2c09203b6a9f2a6415bc83311d3d98f911f6add4ada8399514f0aa56426ddb997142563b588cd7c656993c855c41624d0236e019a413119b940ab8b5e38ccc8648a34b2521db5e1d8d2805993c0e791422e62fb35708ea918689c13a6e2c51326b12aa114852e28a5d225623202918376298994ae9ee090e36524ab48b554488603626109d2836f586840d333f5db4f8aeeab2067e4b18614bdc
                  else
                    0x13c9da6841c866eaa5cb111852213468c2b8ea30ca669a1d6e3e59e0625a2f4868a51491e08aa4f8613b4463590b817b12970d974b24daf7e9e91021184df487113c90f044e04caa362671f361b02bc6022a38a7a0193e86ed50190c82cda0d943552740357970d37ba7c114657a0c5b6703a42062a908448487216d83138c14b2320548928a8f35491c45f502e53f330db048aab0359b1651d10295454641e3d5a2185e88755490aceb25a8a024f5b4dc521aeedd940fcb8e067c04f153913fc0040a32164223588c113b9069a3a82a098992613d12b623f0f800443404fde45144a88ad9e43813464c6e9c1c972b49ca76963a63646a894c9d657aa22cd60882fad7b54d51452e8996176abf60b1f2e2ca274e1afeb93214854a8b583cb5d180959001d803905a007b39010870ac487968893306c70986ab0372ce44c8290c042af7c9c96359d535ac5401b6d1219822abb4896d1b6
                else
                  if c < 3 then
                    0x96b8dc0b843e8614b082976fa2a659e82b702b073e794c4531812086420a822496d93429e048b0211cb05470d3ee96204a9d117953d0201859043928e03faf1ed4f26716a00ee43b8775d1dea64562644aecd9876099a790154506613b4a34a129a562eb146854532b4e43b663a3bc1cb638342fdce068d4625930423a94cd881a374cb8a02c3c0656010c96d2100950109f8776027af0914352c67aa656eb8db0eacdaae3082a18092934f41557beeac4c4270e386e90d1c432c53c88d05538ee060e588842fb465c5aa269aa4814214b010e210470ad1d0f5974d269eb071f617abbed1d2462a45a90e489b1088dc5eb932f3a166e492746ce07981405d7b70d2f291269b9734e903e0aac76a3d3ac2d5240e7e9109a54ed51cb6b40cd22aa8b20663030b67070b524cca4384c48e9aed62f966aa21b61c0e0531aba37d11c4fb47262b257c91342218b37b55a168f4adb78762ed4
                  else
                    0xfc811872d90f7c89bde3b7d90332bdfcca83e15d677ed0c220993d9376ac674cef176a0a60714382d23311f0182b092a414c0186245d5f1780c1c0ec804c88f5733009994f4008d446564e4e8ca94d6b8208b6349e31ab6a4e218d264cd8494f02726a689581cc2b04a1f24a2a9000a48cb3632ec0544b18057b295801b31703b3714fd42946e2e9d5844e54ee4b698d8097509ea116801f0b267049ba164eb9b26a80b30a24bda856bdc80510411e72a23ad1a61a628e7122a3d7ca0446237706e83c9d359d392b8f9700885cb40d2dd2a50e6306f24f3e240102b155de018a148c2acb5c50388cd1e9650e95057cf23128eb14aa08d50887af5ab01c08394e5cb86100150767aed90ad8e018181b3454b9bc300888006b4141948b641a12e865776586917a7074a28f15179935cbd3e66d3eac695118ad1c821d60fcb4a31e86ad116bf86d05c2624d4161f25b466c79a175691ebc
              else
                if c < 1 then
                  0x34c4e480dd05b93d02902694d8aa5063205493a17351d0564b43b126f653496f9ca302965b20a382d5871af60b249f97345c5bd70b060394a8c822c4a9a67b00e9cc019d239779eb9940a25aa3369a99688f27bc7115d7a44f467626b250e46a5f73199c2b87ca3d63119d1b2f8c115099b209d6a539aa2919c1a202de4ce074e4414396a6b180b9f009da6f78d26b6f1f1c435cb3b0cda30c9e8eed32d128359266fdc34601adb4401462352446ac5de22a75e3996e246a97b502dc9cb65b86a1842fa888455af4e35a723c71096bada30c86890525220eb2064296a3ee808421ed030b6e0a2a3ed14a382cb16f2eb032978ca64b3564e2051cc0a8594443d3088652a4f8941250c96d74ead44524af42645072242d8b05796b010340b5141c638141e89b6f259262f01360017ab0da455e3d481df50bad1aaea0d9e2342dca8460c2dde932cfb7373a18e877df1d196e92b0d00ed5
                else
                  if c < 2 then
                    0x11acb920a67035e7c719a451537056804e021d2d762ac9c834bc0128e1f02d3d198bdab3af3540ec80967081844a488848af12a27729f26b8f110d6f7c9a92d4e1ba3346a571f3ec5944913493f64520a55244c720c9da681e53d9e0ee224e42ba406c23189e809449e15a9eaed642f1830ed00ce09d27c1c33219042cf7691edfb484d8b3f55a1f1d1700924c4f0f62d98c2768c6d0af08ea24b645cb4cb04db60d9f98c08683c536111a69303b3348e5c7a06e3902e205999a1c13a4cdd01c1d5aaca2b71e0d6360ec280f05825d49109720c6a45d7830976f6fd8a86c7af6484ab10344c368262832988ee2f8d2a6a8a7592cd6ef243e22dc3032b1600b153591e2cf26c05d2a93d063af8d00544199321db698109c7ace254b1ca10ba4289ad8376904d39114db8353000620ebcc38c2c2f6a129ce2842b3767802259e49d0a1f1e8c58318024bc34224510d288611cc1d7e81da0
                  else
                    0x9d68e690e859406aa3e64bc9c6bb58d3992fae36a3122129d6ccdcad29c5aa354b002875f333a96b904b45c849ef4d1a1268bd94d70d8e343c94d7964eb33b2e43db70df2d86ce4dc536d3e056ae80d9f75cd78531d8da03c6345a49dbcb66c6333d41fb8b6d0a18ab28114aeaab8db40aad070282aa6718124225a64f4a6e2314289c04a46e2b185785bc483802d2895da7b93d18b68d9d8d4a1a158109ef855f6cd9040855586eb205d00606beb4943451c244b405596319d253c35a95f3c497c017582e1cd0a542be1569222be42eb8a534fc424c1d453942992b565ecdb2363515ad81a0069d99e2a8d9c8809a34eb50c1ba3cdc0c83ca42dbb6f24214c399b568a9d4bc01c089357e69cb244a4a42869a12b127db835a0cd4e3601a6016b85837d4093af4b0489287b94cb4855026970f6d71acc0ab68153eaad3b6244025065089b4c3e3288ed4f8a222cd9bb234d36143c4c0
            else
              if b < 7 then
                if c < 1 then
                  0x5a69e7290a3320c149272a165f647a63e6138083be24235632e8cd1450ea22aa2f364a0a9d28a60bb442c2c49894c51978dedcbaa91715325ab37227919e1d21934bce1e3b56604b1a91d0a214a02a6613563484747398242acf1b4adc87028900549288c2832646af6cb1ea33c4d8471d53b1c5d919844abb8aa6e82db031bd30f2242180d21aca6b2fb2b6daf2a865e8b2b83e95b0ae46b8c02862c111499b2426537695c605b782f498e2962076612098890f421b0dea61a0a4ad36e40d81eed2556f4c0ca0a02b0c64748dea10c35a55163a469606b52976dde92e69b412e98159ed0759606e6d02a711bca16992c52509d55e2e6c0431a8111780a2176d2bd3b6bef5c68f64dd77206c2664db8334e274c36852c62b312485850e4a6f159bf3936b82954c50202e049c0470fd83e09b474b140063c81e0facc6c0b6692995bac6e502c18f141980b9e85492273f66c079171c26
                else
                  0xc422c384551a6c6c2398ad112a5a20ca3591ecbf74b225fa15a24254f8937251dc300c218bb5f5c7b086620509d81fb3a29d7de187114fa3445a261412015666dd31afd7a2a4646076e188d125614236600b31c019b2795563c5324e130be00ea2b6593562ef87d61b0d15314e45132cb05513e31da2be2c4d338dafd10829306240163872cb0077d48dba26121111c4d2ad84e6d4f3ea61cf34f88a23a368d33d0aad7c14442805366c1ac140ac6a92dbd8021aad04ccd38950812d36f1f008d06105b03198a08b64326c1d1c150096168c11cb623220160e10c3aa16dec92b0a22d92e27b02642dde2a78d063458b014c40524b0c871cb82c15db37460a848c1c322ba6420a45fd0b87c614328e53294001424ea52a4b712c4218821dfae21c4191067608152bbf8caad593b1c50693728d8af126378d0643b4d02f3118d060b26baecc0451208967185e9a404cab80893b151a0c0
              else
                0x3e3d22f198592d2c236a0e4d3e73108a55b4abdd1970ab7023e0110012a378b6001abf2aa1130a83452a71048a310730641c8392d4705aaa5d2362aca1b4a20cf09a262584bb3a8485214fd9aae98bd60a84c256d12d27f48ad0a44241e231d3c2b15151e5a0a112774ce0a6d00f5906d63c6489ada404a94a90cba6b07611b8c5538e4b12559466d7661b9e76d07a728e187379d90514525a265cd50154e618a578fd7a216fb62c090a1a31992b5672131a8752101af89346a88a4b5228f371cf10c9bf3ec233f06638ad7e22a2b0c0b42222ab975545849d620b4aaa920880610521122e07189c25320b20000e50d16550c55018093a182f93123a3a18a7118ea776315aa7d49f36021d42d000952c98ce05b4f32e44229aa445e60960886d398aac0bc87553020784a8b2773a432b4b9780a3747c988627cb44c61847255a9282095c5033a65355188b74ec08248af56b56c36bd1
  else
    if a < 22 then
      if a < 20 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0xcde9c030c15da41efe0ab166408b802c95c060547ad243026856d396853a68b12fc84b0e64125611a4bf316167f25d145c9d3bb3508e84131638b42c20225efc4231c4d6dd08e2d3116fd689940cf45a74cc01255c0a8aad951db20c2804145ddf6c4a89f5ccc4462576e1b3089657007a51144792c724bd9e098c67d900329440b620d609247b1b82eeac445e8017e84a50110d8bca535b0978ccaceb0a659d7c05b4a573978b682ac09b92ec52589e4a100ed836443efa4822554a72f5588321031c0a55d3fb604254335929026f6b4e2574e9a6f4240b085a81b572c4bd007a8d558783a42c69fbd6449131044c3bb9eaa0cd9138dc79699f9f22d8c3c4931cc7ab0ef009e5168da7222068e10d0270badcd76549cd5afafac0e783c5b6d6083b15905e974e18d86687a0bc50088bab46b894d5b88665a6b618d48d26b3eac187724d3901e02c3711ab53a24b054ac2dc39a25607
              else
                if c < 2 then
                  0x5083a6a44f217628c058719f4e056edb5546cb600a984cd3eca2485066dda34fa8290499fa71cca7da3b348ce3aa998c5574d9982141959f3a6c99502a2a186c3860a3a68b4558bcbc15ca0fa37c6a1231aa9b948239058e845f2246c4072bdfd21616d3100aec0048445923812c2f94629ba08d96b018722db9a508327115f2a241c753987e394828a64506312bd96c0ed01d41e824e75d9a8a59c56b4e0d208e7645f6278f926d48f89755e616535994b369c35797170582731215a63d5bb68254aab04da2a02e133b9f5dea1ba4d534448cca800d4ab296bef5b9ef1828626df5b4f2d82aae5e90c1250d89bc1188c5e2a88a06f0357b91eb8a10f2f53b378d2e67247c411257082ee125185457da147100687358a94e8ed204e2ca16011e31a463e50c0340bd22640b44549d21e736c5b19261fb94a25a050a06f511494f4c8030c2095293199142dca5d555cf089ddc03b2d61f
                else
                  0x13d0818b8203e51288142ef40b5469c4de1134159317215372512c186a4bd216fcf8d482d3a268c815c5c50bc1041653e549573cb0d5219746cb97b6fd74692e034c604e88b9eecc343330298674025c8d1ae0e2e402bf8b6cc875cfed418f5868ea89489770324604ae9f57b239dd12694db064b022f6685d25b4149a9063ab3f6004f164eb833e683ae14544cf42a23e0842032a407efeb978f00c0d7a8672b3f16b83107a34ca8b873c0690c391290203995cd08ad5ab5b310d52a3138298768d4083cd2e01b45451752a182eb2c20dc6780d0c5448fdcacacf46431ca01366ee4a226e2ad1b2e046082512662c4e15574dc0710143c14ec902c10c8da47ed42ae1d52c569125c083f52e22596962e544dd8190ec0e0468e8ba2601c5e82ac51ab63cd17369c31b3716ab0384a9bc89501b540d202c3d7504c5696d0f5689381229621d242c7a826a1b1d90d07540d41b896011948
            else
              if c < 5 then
                if c < 4 then
                  0xccbbb809df9416c0fa994b8a0335566cf48627d656c1e4554f4cbe629e3389c4572f04edc9eaad568e54159a2163cd566288351612e7084ac9c27792d7b14f2880712327b26e3e7574b81d3c4b257d81774058955aa5182825a1ac38b9ca4e6e6095159dba4c4b2756ac88672a8f2934195db6031db55cd6380120855d2c5ebc42ebc724a008e820ac515a4d7ae3238d9d130954d5034a1360302953c9ad2b46427812c1105e4730c422b420148ab2945ac7e19f9ebe50448191ed0f156f052806e2821015d1c63196c1a6a1fcd397accfb4dceba447505e3efdc983ca64c1ba245c0c014dd53609c5c0ce0bb79c183041f6e72dc0b06cc697208a9ad6f8a583424e3a22fdf90885d3117aec8336d8376782b3764e081e3f39cbf46f5b897951d2d9940b45100c69fad6a348488c1b91ca6b2d38e55d028e09b71636c23ab65c2256deb156371c4a5d21fd5b28299ab2c9fa76575b05
                else
                  0x11ef3eaa8de146e321d71251aaa7628a346294daca23af95b30635f92b61dc1158f2456a241b991593c043c1a21e86348532ed3962ba49b5a5683249446443c2a6c76045c904565803776e9173b705d070a502942693365c5472919249319121645ad35710272d7d658642168f6ec38a03e7bb2d441540621dd74c600df2c42fce5f5ad8e7d72c1200228d89288b330f18514206a5d1aef4f357c39f3c6269a06228503c6cd5a5063496549966c1d2a5e9318019409b4fd88497466360eae6cf1a868274ecd6bd51321dc6a28c88925291182827bb855c70d092af47a086819896efab18a400408f8c958546cb6540cedd013db9426fa05374a1ea499184936c25cac027c91c6472bb51e30c88b714e121ee69310cb565f7670dcd6a762375122b459b1d3b802daa27c09e00e3e069af71022de09281037c4683e0c9ae3870d0460212089abd05141b8257b066e6614475665404c5c9e
              else
                if c < 6 then
                  0x10e00bb94173fa2a8f3186ef0565c70fb0a100e3bac7198a54f92588c8629c50c08485536c484532aa081218bb808c83604f578b171304b909052e00e0583b562717b221f4c121c415ae4255266ae3cc589701a64a814782814ba86156863504d4eb07a241a6d6bd39d41cbc0e7ae0c0a2084ea4a0089a2aa7223b7ddd67018c90128195473008aa2a0cdae5b70310a45cf471405b006054397732c458ba2078912499c27b48c0a209eb010c187097b82551702112e285400a22989b6a0f9fb51e0c3d21d049ce470884abac19c6b07d0954a56fd5a381649109555a5f7a1062e7179ebe74e45983e3116f7935b5f5ad5c001aa966d462dc72013d62b42b0ec1388a3524cf927e6ccd284183da10718867c3c440a61c6a95370e256f5e68566762a8b22cc49a4acb19513cbb8a109c8a04a424e02e839a44bdd97914429134b5c9290a4fd64a66034b6191b1c130f23705aaaf9565c56
                else
                  0x1111a326ec3c850bc5a08c0d68f8c9281c2ad41819d2855e172c4b4bc7209d8311bd7092605d769d2c0ad4af3ca926d9a7f3cbd73e8a68b1304288157dda39535f26941a44f7172cd5bb2d2cc6c08640674a7bb704008cbd5ed97549adbc52827b4644d59a5ec1f490a8dda01f3c05c820253f702d3978b323cd021c9b822cd9da4d4aa3e1c755dc54b9a5ca314a3aae15eca92ddc0012115a31744d0269353a94d009ba576cd86529538a340d124a60a5abc150c4aa29e533be11b8c8aee6ab0ed5f3758c632c20f8551727838a654702b3ac1f23635ad5fc1595961612d2ba47144aacfafdbba884c384e8bb29e29b14a46965c3530e085475e81424e51248ea7363812bd6264d299a288ccc70beb9d45181b94345e48436c4d23ca964094a54456146e008a8cf391230dd620445af895a357997130e0d7ee51794458d6f76bc02c199bea1548a61f691ce6f6c35a056675c9ee5528
          else
            if b < 2 then
              if c < 3 then
                if c < 1 then
                  0x1545cc740a785956174f7e7c62dc032a20856e2837b7ceaa32782414e21a12b8a284c3c3c5c542c9c39615dd288220cc2bef0cb33e5e332906ca048c8e1da3ebe9a97eeaa9f889841436aa8ddbed4ab9aac4623793681729356c316acbc46d0a82eb461e436454b55bc3c5d5b1789cc28914556ae2c8e78c0aa1986062b7f32d89bc12f508552e0414b56c07020cdc373d0180d612862a020bf4054f1d98442d11f3e1188968a5125722da50ecbbdc001f918a2814ab07c01c4f1115218d4815aa501825c70a2a402c9cb9b5202452499494059bcc871eba0bb0c1135468306b6d2fb654f04371875a4d082952726589c84332424b204c2a00664871ead11b10a08dd8b6a0055cf9d812208cc80a5e1b3476980a1d08baa362070c39540da7cf259d360d6a04826548ae2a0a84c2afb10879a959038480bcf69b39c654be1cb15a076ce73b4add6b01359d3b2ade2b4b0c9297352e1c6
                else
                  if c < 2 then
                    0x81f9f62d8e1081404949ee0588af594484b343a36eec2b7235d8067371c3b49695156676d18031113144da387423d8cd965e70dc06ef03ba42436af6e541374c1191a7d549304161a501021c923dab37c1ce3002f86a9286eea00e29ed91ec851714b26819ce9ba2380555b092174e40740065f315b522b6258ba020843e7289b248d4096c38cc28579f8842966401e8d50b5d61a85b6612820d0e688641a58ca07ca916694338463653e701442440e89134a4e8a42e5213812680b1a8e463c2e113ca7b14997014958d1f44f2880e803a2afe73c2b0589daa1551d2b40b362a2d0ca5ca4b2a470ed9b14aeea738802c0920ef9bbcaa40b6d45113b06990c82d195741314a586a5ad93e1c7b91e32b431b3add535455a16d21fac2b4482fc140f16a0cd7a3be91d088945fa69e3a0a560ecfcbb09c24492898543f294397764d4d4639f203a19cad5226850bf646cc9cb8d85047cd1c
                  else
                    0x5610a2e067a12e9e3ba793e0218285bd0a6eaec104410d69d18ac1895169a6a241d9c032827188cd9c5c2a118528895586d02491308e4077451472524ab08f11532b11e4504abb02679597822cde8590ae1d0e3579bda291d61314ea6313d72e855f0c18a9139a12b2c20dc0476821825d4a03eea8c3328e58d8ee1060185afaaaec28d3bf0c2d680b9d145f218449f10e877a4d85e7c329a7434494eaa5d04192940877ee2d9fbe0044604a21246ead40582a928fa25174b4ed65024c7d6d98e0e6cfbc887270304e090c92c1fbd1a9c12aa87071f7d8345d014c77561cac6280cb44b16d222aa0831377d13d961d336a8fda0ca56c7d62c385897454f81513511e7b02b319472c973a8a50c9a71cdd247a631794a19c3b2951f9a350c926e9e4e25209b79b26d82664c8c6b20eb425ac201e38118a67ae269a6901ce0524e5af29586580a89a3eb2719a512c858004a843d351480b
              else
                if c < 4 then
                  0xa53d59f74aca44a5da520546ad02a405808627a3462e18627105001cf24b21d08fa5662a6c1a6841d5a48cf1d3c71bc4a086ad20f814d02328dd06b5023736b0493af00db2380451268f67553e95b07923c491ac66db3acad3cd2141752a90c690164262a7ae1027b82869e5c6e92fa87e0ca291964b94970421298834a80698d9edd7babb48e41b23aa3878f50de1e712c03451fb51621805313d651b1117265eed58f901409c8d246a162c533456a62608ac02ae7d552c0753da3a623ae1f0a39bdb28d1fd9b911a30454899d83483d07cf1f0328b83369ad20c23125a22be8463c32f4631b12dad225145bf3a807d8782afd0aa0aa0240548b6af7ccc99e69e118305633470a51004ac78c96caca178eac8ca554401b6c08b53e691325c5063b9482bad06a103dbe7d2a0275eac7275abaa14ca0240e501db9b1125337020159886d0f40a5a99332256092646c41a3e8c91252729
                else
                  if c < 5 then
                    0x1167ca2e1994779743af0ed0b2d35158c2763eab78a4d15fb075a492aadb9e6f5e69c02155d03e46b3b5e7894c6d355869c061cdbd50b9d8b7ee4ab8fc210257e01324155429e4deb668ee896085499e9e48e1c9b0d3385f5879d005d43f535210d023e98786fce5888357b40aac584305cc0a68d659e2e0823a9eb48482805c8fb12ad0f87065362cea5203526a93bb39a584d80abb02be742795a8d5a775addc08afa36cd2302669478825468476e349536ca5cb5274d79ab06eed690f1e36608dcb4b4f204b1d02336437dcaf855c7ae3180a0f284234ca44e71e727a3a7a156a825229a1bba65f8f107c38d0b4e6a07a4d6921ee118e24f5843c0ad431ba0cd3c486c2b124889ac8caaa092269c3e20dd2175450a3e43022952896ca0985181b76d80af156e856c011c82661898694c2dab3e7604428766c378e2d5f62ca5353a718510c4243c9e2d62a069804d0ebc5cc28f652f
                  else
                    0xe5692732e64aacd991982bdf438f31a2e4831d58177db4901443d3984ee2868e15b99ed1f92a14ced7217e40366a493317462cd162e4444cb47c514681d36a347c99916156a51148d3d5581f707dfb25e013d27638f9e14a90e0696533f99086a40400ecf4351443568ab89b116c1e4eedaa6b0ac78e7695a9b2021a21943e66044d170f86bcc9553706d654299cb6c252bd00b08295c7dfa082e4edb2728b4e44d84cf163e517301d930ad4141850315856b528e05c554a335219543011e4f022e2a15ab42591c5648d0b5ce4150c991ab6ca01c22180ba8abd9367550abe5a208a074e27ad10d85bdb70dfad5ae6bdfba4c5a27c7da3da8d4e154ae109d109ce240a8d8df68f8cb9bd82d331616731af6afd0a71ad8e5d32cbd9226031521ec04949debc944d1a33570332703c2c403463a19031abc8624c00b6a46170e7814a873e847570598422428d7996643baa9d5b60e4e0a5
            else
              if c < 2 then
                if c < 1 then
                  0x119e0644bd541013ee911eee44a54e0d8fad12ad26cc6b877736136a0d884b4e92033bd3e09c2c0e6b20a82e369d00812a250505a2e2dbe781828b7d2d7910aa5c3660a8cd11d6a4bb545e18a8e5d9cfb95951630a1b845c692c9ac22fba02fc4ca1f4e3885d123304d4df07b291aac2a8034322d5aa776e00b28948f5576280442648102066e7a1b32a82772ca73d04bab517262ad87cf5601b0528be44d862b5a4084921293a42265d901a303a16a064387a9ab004c5d7b06d69fd12439bb59d1ed4f331aab2208cc07294c0ca5c4548700bca8a0a5e65c89820399c584d322824962f3a0de9e4c19f9f6c1d7b612dcd013958e1aeed50563a09c1a0142680355c02498c0a08bc00fa812ed6137d32f4a9263e62fe35d5f651d91e7eddfaab13d98ae201855424be34f663d616569672bd0187a66ec57a9dcab989e1c756588b7907542689063a216649bf20149916cfaa46592d103
                else
                  0xdd154a941b85895ecd89afe64392884430708e20a579bd0bc7662b8ec505a6232985b6069dd3ec1c36205cbceb7053bdab46a920f7170828cc9bf824c712b73d7157cba3da1080526004aebb7aede138a189df8944786933d1b13f0229b165170f90111055504a0934b9d1063309d3770232998905dd600a8469c2279b251abaeaf722d92d44dd3420ebd34255a8354560371d0e192768891a090c3d0a472f867c26151ae4d30a936ee2e6c6a94f10ae92e4c05c86884638a82182d0011174b695ec1c8e212b0592ad813b347aa094cc8a26b23bd18297076c9e7046e7c455383e4c3307ab4182fcbc5ae84ec050e470c7490bae1f39b9b013a9df0256c0dba585a4951a7b624e6a2738e2e848511b57832694784bca3417325a1af618246a1e5bc7204a120d6612216f0eb6a866fc83120bd52e2125f6b7dc510301ba1ba74de02a3a0508b65b2e7b02db0aa7a82920885d21506731
              else
                if c < 3 then
                  0x8238d9276589ad7209d04790d928ca59ca8229d4231ef0a584f035b4aedae704e9d0a6be5d040dcc27a305e0b32346bf3a46c8564927af774018f7a6a79f4078911bf5aa41084448463094148abc238394304a6b59817a52db4508ec7c3935ab4d164e586a608008035c147424635e5a69144950073b80d5a4334e53b032a1e259f5ea20294c608834c8a9295aa4c6019833b904cde0c39ea52c798b89d54e0fbc9a1cd78da5877f7ebb78e6e3cc8b29e59477d93843126c0853529c5089e2577714492c4a19b9ef628da93cf1b48c1cc9aa0d53a6d683a98c72148268844474a95d3ad21924823208705767c6a07cd9d022d89cb0cc5115cfd4b3923df8b4a89f88b21d535280aab822d24028c9aa5e8c8c2c2025c2401c92b8c18fecd290ae4212e7e842671ef22697ad537350ad96ee26315d507d2a44980eb2a925e22c2d4e568aacfb15e9cbb2b8e2144fb0202b39b5fc0ddcc4
                else
                  if c < 4 then
                    0x706c0435600410c023bb5022bb3e69ccb9b04a599ed93103750856813e433324a309957cf9c0f6ec42705d75b422db9b2cb5dbd005dcc14e65680910c308b6307c917220341f5d3cf9295b0b8964a478276db3b4e45907cf10ac8cf21de9a72f1a0d3dc0a3f04dc2af2e1bd0af043282362d6489280a2b624d995218d2928149368f8508c05d78e8a0872506653c366a4017363a73f153666080a659678c65108670f06ba4993c6d75b95369afb156e671dbea1cc2bd8019a30d8a3b4979490c14434026b9e1c77562b88c542a48e62936342a7a4ad610049e96daf0ae921b541e9220a1c1c8a4c2ac69ca4b1200dc74b7848e9588f17139e7064d5631d913f0ddba8abc300a85672a6cec5df28d23d1846834457317d282182d4a37d2bd586058074dcf2e6e8c8bc7aaa305552212752a232d46b1f5f95483a579696da0682ba97ebcbca2445020acf16363ee61ad0ef4d86b2a9128
                  else
                    0xced34272e62e2324fd34036c223c60a914e82fa51aed68c6c78fd85c80b1204f1f93986685f0536e0f69726d9035d3a92e78a9320241cc9b25e346869e0f467dddd32facdc393a7c9171644a3c2ec2d5f354bdbc4b04a7812abc86309210510647ab02081284ac45952203c451cd5c5245d119eb0d5d7728e410d80c8a7519a139002ea510a4e28a31c3df21184a36e75c506edac483a85302be75cce1a153960b4500c320ca3f2d11b08364ef369d50ad94c7a48722418a32289ec018c89d26c248363b182345517025a6d4649440705a0d25b3a4ac94955f4259800d225e0b7cd57571c014b0e30190cc4bb37afe2d26d32d374218fbd6928cd18a1652e0d30fbf5b3a9a920c9620a90a94b3378a277c4ad4f1f755c17e49b987045c2616094916b1671b54d610f5d6028e060dc175b0dc430299451b4226123e246d0bb6dfd79a862b65aecdcfa115a0340c4dc1614d61e32ea2c0
        else
          if b < 5 then
            if b < 4 then
              if c < 2 then
                if c < 1 then
                  0xbafdd430cc814ed61c952489c6047c75944043bfb4e1b9766c6bc8894aeab380c6be8488cdb9015c075039502b8342174d7cf279e28e87031a023bcf5b427ad9ab43460bdca536532ba753249ad1a91328e38538fcc519cfdc3aac71ba86e157c9a91838898d9c833c389d78d2978eae9455176cdec92d240544ca17d5626e38eb418dcc388dfdcb31063309514bd7eda0834aca8a562ede90728ef1e84404dc3ab105d2f024b700891a8a096b8c7c281380d1dc30085c105487ee5fba85b0d8364eb12c514db6f021084522993943ae25702271132aa8563e282929a008110e4193f12a63918030ecba22cf49580511f7b5198ea3689ae087668f135284db6c04ae686409cbb6151892adbb43ee00a22cbe34cb40943b68e4f1b235d714072d43251403549b291971e5061026e800886c91944f5a5071b012138966dd8443a986005071a0444cae70b42a080a2f0a02b5c0732c91e0
                else
                  0x154aa39af961504f2e50acbaaa55e4114e48b87147498fbd5b0c85c02b863d975dc5c1cac7311125251385a15ead3d60c5e6460b7d6499d4f0dfd72670fa7436e0bc50b6e47084d3d6987108502448bf5e99f2f74bc44a2428bdf1982c91af80e4d2171a144e44e00448a58232ea09eacf5cd26d1c7529c8219db446382975cdaeac205a89728fd374dde2faea9719690260080cd92f7ef2f30014954b576e44a3c59bae0cc96aa08c44d6a56acbc004a62c5a54381376db3966a6ccb66c9b036426ba2be259a27c2ad2ebef4b1fb0c6a43ad70cdf56f00dab5085b9537d2be8ce69cd98c661a2e722a99c08e01ad0d8bf702d59f56bdbd4907aebe14dc4bb0a4c88e0f45c904ecc5d360028ce0634489b8d0c94b49931925642d7364a139b556247683c522608a3d97972daf460c83e74e0e1466c62d0be51a2a2a1a72fb4728b384eec091f2c4580e310a9408b05c1c6471f992ebb4
              else
                if c < 3 then
                  0x80d474c149b6142415092288de1ed5cad9e722a43d6020f2ceda48a6e99570af683ebeaa6b4522801d37717c16579f8fa4844048f24153127afdf42d6f2066129c05f40b4a0afa2da0d80ba60cb6f278059f36b27da473f7560e770a1a908cce98216ae1334f8406aa0ad079d2ad029e520aaa2e8c1b78118d746c2fd290b0216a6a13443aca8d1b69ab340d021ae1006ddcb35cfcab802b33ae62823755c747827812c0a6dd405a701c9b22698ba8b2908847d05a8f5529952441502414a94457d5222530ea69f504d83a28700b68c0208ecdac9952273c87257914651946a08185a6450da558a8357184e6c36551c87a342b3cc118fc54491b4d1edaa4954fc3236ced81c204b04c330cad06f46b8e86241a79eb0e250d3835f6c88c0d80649605e2a53d6f05f07742f03108c4101295a9c72a967a38c01cb1acb28d24375e1c6d541184850814b5393049c79c3da4e2bd4aad0c0a
                else
                  0x140347b06c8c5bc761a7b650fb47748e1e3f5c25b14426089e8a70d0f54199b920d8c472400276c4a8b7272a42361c22a2f29f41a77a6455b75e3e806263d11694cd9296f5832159538a0d9841d19b41b8e21d5525c34cbcc30023418a0122e220550f8b86bd66dd8b0f08c04f36c179b1cb33c01635232b13bf54f81144c0080d1d1ae53888db83087dbb44928d414964fb84870fb41c40c41b2d12ad902d9b4bf30b955a68b401c56a26a6242007efe7da88696c4507c702566e0887f34f09a2fae1728762a2764a28c2c14fd4ab459a2068a2d97f552a7307e493005921393192d9969271b8b5c2370cd4f573109b152ef5d37210aa291d01232a57ce861ae6654a91d8d29ed4e1e0e3d98f08f1d8c18d4340b93c88a5a88a22c1255da393ae9154b00a124b54d052dccb31611eb754d6ccc8cd6924ae96b117b2ce451096aba811a11a91482db192ab07257c0ad420d2cd137f028
            else
              if c < 1 then
                0x152a437ada9867f35dcc9e42ec21d6571b2601dd4af693a32d62b26bc46d9798120184575cadb62cb987e99a091f49e5454411a262aaa969d067aca52a8c76809c4c522d8238601a2310d5985077971e59711390c7560740913e070c99217c16dc05569a52bf180a700d470a94e05a91c2f0235e95cb06c08b395b68a0d51380837776f2c1558a037926409547c79fc1591ca672e801261ec14626c15f6ae8d39b8117178eb45068e58ace0219732a828729bee23572d358364f552465e28b406a3c25864e54c0bcdcc3589045a632d49a9425d1dc12f5e023942ed6a32114a5e6191913466b73692321a6bc13e2558dba8cf9da17b48ac56f82a9b3b44c3b9906944189ad3c3e99fb2817554da4f8e551b7d63a3038022ab16cd01afc50c72a0a16ba2ae3c790a7825750a2e3b5528fb4acb60b4b6f0a97102c5445c38b2338b45857db44bcf595ba64e102b16ae371b524ca5c40d1a
              else
                if c < 2 then
                  0x1329ae84d5d5a8ca0ada2e41e9378f912f84b9e192064c8b72fe7be5f507bb3a6eab6c0c6c39324299e57546cf52e1a042e0904ba481b9cbecd0c5033c998372ecc6016058e08517df2234315c0bac093e1c3927c104b98cac5b3a46508992dc9491c0d09abb35dc72d56d5d011959ca021c18be3979e0431238727968e8a021a448de7d6be3acb9053c9aca164d28869cb520efeaa7bc2c71104c86ceb92e38e011a22b669ac2aa8619585ab0a418b2cf389a89c17aecd54f9690e833c368d002b9a57a6adb59244124b510c02c5aac13b38e23281261e372515c8e8f24549bd04440a03d8ae14c512c95499205a5c59bb079d1d50e54d50cd10bb0621658741d63b6a18bd90a81d2d4b0d9a77a98957ac854dd9536099231ad2ca2fd252a31eac0562262e38270057a12ca32b2f051614d2bb065e0b38605ebdaa0d8252a14cb3b2459a22f20f604ceda4f554289d8132fa6be10554
                else
                  0x14831951803ac74201a472ca9b28015bbeac21c0644841de7eb4732428dc1a22bafccaec55d1965d2037125fa77a5a95d22d4a8c2a24356a56d33f237962c58d121e48ecc4746a03171c08216545da59aab9a4e923c909455410fb0e29a8a8eaa396e22b9b051cfafb805c2501460c884bd0ab281ae241f659391019394468d28980cab846d1c5b2bcbae2272d8e5610722db8f660a15d693dfa86295dc085a95676d05172df03c7b0c987620cad612a2e9292540a64d3212b3d718a2527212e6ef04910e3d03da359baa3892fc3001011c36b0b0a72c29987b18f3a36c0c90940c9da4c74d4c93465aa47260de80b24228b318b638044afc0793c2906939a477c3a1af52ac40b7478f4602646aa920df6831229bcf5ece1d0d8303eb4d3e1a366b394ae75f917efd6a87104d7b2d74a6c626de1831a0d383e44414ad0dd5a9c60b4c34c968edab2f089684a00901a0b929b4d5b5dbdd
          else
            if b < 6 then
              if c < 1 then
                0x584a4782562c4a7989eaabecc2bb109bc46b6e08a572cc51c2822f26fe94e923403473304b417414dcb758b483632dcbaa3eac35651e949aa4bbf5a2678c245a8476d71d96b21d44e7f1a43090fd305629da420ce402a66599815cf5f9e5a25b4467203bb14ac85caa68da6585511f3f1c18181046335a0cc553f12d3f82156363d1d1925cf61466692e14583e71d1064f003ad5a2b6878fdb9ce8851837010d2e766da6089940a4451dfa68eccb8af9f934f405091574c9db4e8010093a8b481497d2984ca1b4ac19ba1780b502b28d1852961b14ce471b9c9498f645ee25bd303b91af1546861a8c92459560acf1f4e92d86c59a92fb919366990295728411e842a51c9474cf8688a07aeb7b892f353e165d508d9bab9e16da9a526343a956db6192c643b86d9487cbdb5b9f5998d44ba69450ba78c72708d28b15f4c1d01d171c36a985ef553242cd95d549633bbf7001e43327ab
              else
                0x1245d40eed1ac16861344d80fad2700a5f58f1a01496dd5e20183ce98897be6af42222d8230d709011074a51bb216aedc98f425e520ab58362d59d64ad711b566d34bc6083f13105537ad0e918f38dcd6d708a0663ab1c8d662d784b4f4d9546fdf90dc65f305c287ba8dbb982a42ac18090d87b197896a0843b9e8410d9245ea6637dca04a26d247a7dcdd5778d9c64f8995982611325342c04f4c12766221882e345aa123114d170a499aaf1bbd64b18077050ca18a25bca1316baa54a07aa0094e396099d19a6909d70601b59342953d9d3ac4094edd4f10a52dcb72d9889ea0e84b530f10209c659132dc4c109499198cc924ba4c93f0b29f35aa9161124cd04f12ccc05c070d00543e60286951912d345a72d463d136403af7cda700a174d5170152c000c2c3347815188eed99b69043961691a4ab6584d23749b563533025b306540aa482467c7ae97b4ddba5768831642b2a0f
            else
              0x17a0b224d0bb654c1f2192c281b320ea1057409dd0d0d884510d4543caa40551763b227250babc2cf184325a33473c9a808158031b484a36f54e02155934e3720001004854b7e46c5797381013c05b9abe007c6172d7006c858b0924e3370c5cbdb2a649968564f1b16922876f5d48058aeb1a030d24ea74de4163326849369e469212d434920fca88e0dae3466e976ce810f1f55250ac1a9c7754893966c620e8701d9aaaa4c32657e8a565095e043510a502f24347a7aee0094d1d6123284b8a8ca590655c81202670e9a8aee018921417349b8476fac937cc6c3e45487d1b63200e78c5ad84e608ac33403b37e0e9329a68b852a99bb65e30fd46a5b03d94c55439a726d0772a61a9c8840280a10cd9a18ad92ebedcf720d8c698d9ace46845d5652a6b3746e3c6654a89faf208451f0588e9892a80540881c7042cc090ba83c5d0863853057cf894a6416811ba930fee9eb464c30
      else
        if a < 21 then
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x9829b7476e530d1dce0066a0871ef66526e9e0905c35b36beb05389ae4dc2298280c433eb4148b0559a004d5990f24dc7258247821d8cd26d96271670fda66109d50acada61a1880ea20850c440091f5232d434630fcd6472600a40e0a5ba6ceac30503bba8be58d7ae9fdfbd451d792499b96d28dd06b5644574760a68b15c5225445a057204b830baf60582da4f453acdd7cd952d5030a824d54056454e3dfa6064131538fc4189ce381934250b8b51c2b96513da2a6f54b300605601d4db6f486c33e25d53349ed9a472d5bfa37cba7456cb158f390ac7a767902ce4a2411411a91325754897da3360e90ad1458cd9a466bd310c24ccc11200e5af8d539b6a91e30226234cd05998f7c3287841257bcf6fb228bda82a8c1b2d16a932a0c4d45b2059b1730ba036a49a1a24c6242f0f65bac18c30038476d0e6caeaad84dd50d08f2cd91e3ea3597343313731ec856ee9b09b11bb6
                else
                  if c < 2 then
                    0x7988f18e26338cfd4d154746360870cd15006e5390f52d71eb8da3a0dea2396f80a3aa20146657123c130e52d874949eaeb80c582ac198a6424823521aba427c9a5b1616d6855e08a0a2e318b2a2295ab2cf8040d592db1718494511544593d4a9710629804f86340f48eb9327ea284f30d5b8f0a940547cdc7230c98abc093290314408a176fd08032b0934f5ddea8ae30c98252b7a6daf563c594de0c455a625292d1352551e7050f897476f4a24a19cd4150c459d0cf30a48ec32928a3830e1534e902ad50087dc4f5552b18022de0e72c14b9016d495b6857ca54cdf5764040032f16c832515032b2d044b8a65435c0acb54a0b283e3720fab7d662df77215988c0961476ce68a716ecbcb5320d19f2834924f2ab6600a9ab46328dc669691768d69a5991d0d2a4c8d59849204d6b4d4b40830d097616c47b8bd1c15ace01c0d79b2a9000fb4612c14e30381a254fdf07653d2c5
                  else
                    0x7edb6a7002bf0c5643d292c3b71ca9229781e40a82aa0219142a91a43a20058fda3154c2a43765a2255a92a497f3978c82ece5baead7970036318821c44a5515ab2b11ed134f5a63386f9038af6e53d3055bcd5ad8c297714a19b2b25d9a400f33be29e8e1aceb10c171b1334a541b5f192a5403ab900cf0634a26052e1d8023e5d0650632e9ebe1348ad1a72acba19103558102550b1815ba8282cbfb2d8edb6ee5b98be482d99f32c97310c6a65a96f1f6b3a030ba953cbb050aa7b0d04acc0c29a0564cba90696d9256cd0810f49300810aeba016cab0a889f4548283210ac52ce06817429972fd18d28a259ee0422b00d31bac24493821ab98670c6bf094035015295b00a08f30b89a5197c297cb734cc340a947141b19dd983795d6ac85f108d6dee01a0d0ce30ec19d7259da056e23197cb55c914c652b88829ad41728922a14edea32462811748a744d0b1a5b7d1402b28817
              else
                if c < 4 then
                  0x48553bf4a79b831efb31248b506a202d01cc569906226574712c1698f8f1388e10894899fa6a47064d7b64db28b6e7953025dd45e32c5000e120635816d324fdf5fbe2df52b10220b4e5978c240e0be910d79aa848a9a464a9b22c66a95bd37011a6f93458645ab2a80276089128813cd822e76e9c3e96b1c5c24d80a0a95edc6692d4b83667050241e69408c19aa20c2d03ac6e7acc006d439e49bad0ee0b52948979e7f1d43ba550448545cb4310d4e3a68099156b0d34c9cda457932e3940f3901268899d334788002d2a29b38aeac149362054d697161408d1d5016d209ec253d1c6150a714de310e38821590e810a10c45d569c0c616fd2a8758134f29824b6395c748bcb125b10f92c9b61ef4400352a592b43151558b4c2b3a58aaf01b532caaac082da409009119319465818ab5a217ac419a29315c60af682d2c910dc396ad484ed58b8134efb9b04c7c228e09ddb62808d
                else
                  if c < 5 then
                    0xfda84654a61438ca0b184e0aad2f5c0444c5a1474634d8280799189eb1d47b51c7c88f14d4faf46b417f35996b88db0566297ac1ead2bd3901388aa3c2099672cbf70d3032314d1ad40e28309231fb24d1af45befacde1f1270f9a8ae585ad0fda33169405ef01dfa8866cc0e952cf60cdf0b5b20c275f484a76d0020caa70c2608857c6855e58571352c23a614cb311695130ac82f0ab85be9958c462d057ab355aa352952fd69ab4157223c42e2e0d5240efa7919535e21a24c6ae187a731014d1927e1cd133a18fb5441923944dc594af30b10bd4e8d8767e8bb71191449b18f261cddc8e8491cde8c6eeda4c9072ebd150d1a4a6fd422d1cca3aa6483b039f8c666cb886a6e5c8bb001044a2c588b095c946e9425d20417a0a4991a098043b92d293b41b24f90c0e920b22aea30752aecd540ae8d0695919132212c1f30d508ac67a8a2ca54b5931e41530c2020af89002e58210
                  else
                    0xea8170e32f3a09315cb137960e913d42f16ea907447cb949ebd1da0101e607f482b1ad484d88654a9d1051a3992e4fda8f01cc756011c289365454b308ad26621cf5c91bba19794be76f1bcc9d7a4a998e2813805840d7cf8943bd25914883a0203b80b273ea590960680d35a92c0cbee9851162da307856eb95ec059d24455abb6713156e3dce01661e5b27454c68b44c1e8ca000faa6cabf7604a21aa7044cba89d52850648da4f21a9b88172e6a7430ebef91ddb498a13b0398380ed0b10012eab396b92893c584824acdc6066eafcd602d518b024623a524f36aa5cb08b34e84fb3253a090862228005b853c65116aa9502e0ee8590332804506ee13f937a032343805682503b84116541a53f033a36ad352331f3f78ccd9faf358949348b0c2a8dc9c2d71e9eae16d28be4ae082181597322c455b0d15b520c64ad8ef52925eee10c477d92312bce5c805c9df40bd5563244bb8
            else
              if b < 2 then
                if c < 2 then
                  if c < 1 then
                    0x181b5a8c9a20754cd1894c1a9285b42d8a3b697a44370dcf404d0050484f9c6eb0c280c79aaa17142b6b8b664e0e1db51b58088e4404cd2aca23b3677545319062c05275a0d3056437b4b8b0b1e8598342c5151321558da202adca20aebe268e0a14330c6022562a9b2926ac505af8c208ae9918d1d9e0f59a2f4d6689da36078f4c786078d2cd478a36a01870edb07e25e5c511e9a06a96384011a45e74967151780d453979aa3b4c0056a76e6ceaee2ad8bcd112cb17439e6d4ce4e51091c94b11b126c701dd1b2a45c991815ca429eb806612ab56a9717a4923cd552ea251505960a67d82c4651fa0661e0db74ade1a953e41d5a10b907091d50466853e985a2ad735ec44626c9052c4c7bb7a19390642131cb219e33b6c018e1b70bc6be96cb20288426bd4481e7375f326e3103faac6548b69af60a70c05a50e84d636014344a21b38723855b5b800cf70b61d8a0921b090d5c17
                  else
                    0xd140eb2281d826e8c1846c49d21366aa826caea07c702cd76251944b5df82697c09e067d2ad57345460ae2ac7007c598a3456ab060a0be3630c864e72ce0bb2d0444cfac2c88950496870a2bbaf53539a44b544ef57258099b96892e1bbbcd18317a3504b4446537a0e179a9aa883e7d558c9ad66f29be5233a54a983f9d60d3a8046356356c98154164243975086271c89e242e8c214f49da3a42eae3c1cfa04cd10ab5b514ccb91642fa2bc9b77c50addad20d577d142b387582437e7a2ad65504ab99255218d18a1dbf1d4442526543b2d159b925968ec14afc67b5e32e349620022f5794b7593118c0d11a5eeecafba4cd8d4632db77f4eeaa929694d42320d10ab9b3c80c8082acf862b1151cd340e86019e7cd300920c28bb46a3a81483cf5b4ee121c384b782998abae9138f7ef520858ea153ba4021e66da2874c88e3c34348c75499b2934cc78e7238598865448d5c21a95
                else
                  if c < 3 then
                    0x644d776ca688686e940a56ebb51ec5cc3a41d9a0b2fa1b6a08ebbd9b697582354ab658b11ac43491d07a4add092d53b5097a00e6d7078aa98283aac393af6d6d45b1456316af69a60b6f4b071f4a1431b7c8c34c241ac2a4a037b4cc956a238d43100ad51280c616bd52b9b96e98d170eee0a76755d7849983625483d18f78e0b923add2b92203d2f767aa9cee11e9c7ae55c0e2d38388102f9afe9de61611028265924932a5c2b872156248a1347029915bc12b0011245d81e6cbb32b75f866a269873571230273845500f4e2c70004c11a9a9d93409e5f12fe995bcc9ece2d182b18c824df20ed4acaa1aa9296f5cdebe40cb9be762499b2558d49651150b2ef17c0c5904177e50f849aacb489caa6ae4cf0f8edaa4b5aaed6063162a93416f0901200056a62b1178c54b8a13588d42b109aa51965d28ae9dda4dafd623549ae2d7a8cf4f3acb5323d324187090c194182b902a8a5
                  else
                    if c < 4 then
                      0x2df343d40786110130d8e01386994cb3e84a8d238e68735bc6260e3ce5f406b7ed4b8e519ac19557c0601064e729a6ca36b6ec308a29349149eb6b27e00460edd337c39aa13ec2dc30204c566931e0c7068a4222b4ab94ab9a0c6a46ec10732ddc2a68c9d880ccde86f4725a33a45190d0990532a6346aa489790c48c7a46d4872eca3ae021de9f7020d103b6c35b2c86b26722a283a838c43a0e448e0352e4b6d329195449b26885084f2d29189030e5b06439f45712d7100af598c02e022251021cf8a224da331c4a28c8ab9f853ae5f70d44453b5640b61412050352fd056d1011831e4146450b027035b9a92d9ea152bd1d4716dc88be5862530c17863c11387a0125a66878faf10029ac676959ca0d85d95f2a3a08d519c42621bd31a718bc3c32e1f415200f63782218c8e2ca2a488072e52816533a99e66cebb0805c983aa0cf9e488a7c76a524371ce0bba0a14fad1f34296
                    else
                      0x4e458463979c29108db9b5a304037dde06c7cfc5c175338755a5d9502cf9946f92af4e359d760eae43003c20b7eed50a0528287778003016895609c32bda093102e817a2d994665c574f86220140db436c289cbc8e212928d7b09afa25174c17c33b18d60964d1958214cc432f12d340108850128094652c49a3622650a2b0f0cacc073f8ea46b01c729bebd4e29b517d929b8ae0d49d3a4a2ae2a8b39112aa9b76d54a0f0638b8568cab3a4440d4d82b41b31d60eb09a4a8a5307a46104ec06a820c5bb81a8f1d510b06a84e8070def9d0015aa494592be5016059945415e722a1cb042dd515e853cf12e2fc73074f33a80c62b7731bd591029dc263a558673e4c9a172cc47e7174eb8496362f4ddb5bccd89cc03a7149326137c100443a8c2e1d4549c5098ee053a262e3aa562e0b904c64d0ce9cdb6105bc4048e1328c3ab5062cc5921732d21b050080440802642cc33e97709cb
              else
                if c < 2 then
                  if c < 1 then
                    0x128b8dbb480ba3a18f08337061f22cedd23f5ef5b7cea2c156ed4886c2df499d1c24d5b7109570269a6772a32b1e159c792ee74c70d09b6130558f091972f346614442cc4b498b80c8550ebda5b19b1e5ae0f4344e000b74fa1930d39b437d5c31d2950400203919b8146559212de10962124552bebd20022c9b06f05332f1899412fc91bac0cc14ae2c6b32e259240d82cc8b84584842288a69f30abfb945d442e3c8d11640cdc21704435cf4eaf4660987a6ceeabb4ad8951a5a924791d7c0b4e62b578de7513af70329d5e6a7567c8af473072a50c6d3763386df69354bc4066c92011044d750eacb9a66b413a212261460928b13165d3f466882accd0f4b78156ad3dea62a2da8a110dcaa6e0d3584314bd65e3e5975c01d476ad51050b39bad9ec2752347263c7c50bbc5831a970725a977cec8a2915a1df99467951cb91174e0cb34ae4eaa28e64c0744f69a538e0f45341071d
                  else
                    0x9101c60b82dc59081595f04ebfa761ec05a04e80bb59e3d141ac428e769546f762d7bd285a90f519c65261e383676b50b040f40b77432c7f744a43345f2f9e997aaa95a95d7a110a4a60899e14fa75402aef30225ac0d6a3a6c8b3227a0a32aea83e319b45e74a4ba2a0ab55ae2912733e4da84c8c5ab8051c7a2de0d582adc517a3e45046fa705089574b1ef404d101124b9f6ab873a4518284bca305538cc46eb9f2d9a9c9474ef0553955c19b52bdd421831f076648fc2109e2b32acd91a1360d07a33583f927c60484a1b05a2f43cea4762b7125622b88d67821ca48bd12cdcc27c66739372524068d08baa6664c84341da34674ec2c05d1487c9c6189058c103cf1ebe63711d8b3115856c9103b282301b237ddaa2a1ae1cb46d40c8eb3049b91db905e78cdd0759d09017d736b2305adb23695a3a0a155c10d93158f5e97b29833349246154c711cf3ec49966a670092ee0b10
                else
                  if c < 3 then
                    0x12482a86e6a4358318585c14bcc3964c99ab70ca572d9d42180852440f699b7079bd9442249d4cd15080a113d950b07370961604ad5d5068d6e0afb345aa3aca8b489a4df376e49c9a8443026bf62f556431fa9988885f3cb0660a4d29519412103be017c025784d853546b30a8dd46784ca8db609aacb072c2c10997848a6e21c016a2acaa64aa9b8186090e6295d9af1ec53542ab29295aadb53d24e4d55e2454ae01c5525b017b5412a3a42fc37cc14427c26f8f092489a445165969609b0235e9d2642454f7c9982a77699912d24c2a0d567ce0842ac814ba2b44ee2c1cab40dba76ceab01c32c5895087155ae269680b17d8494438f3e02b3431753c66951c02354dbc7055293214acbda752ee0f1f3aa13b05ab3b0b2473c58b4cdaa27889c90fddb6b068ba437065e03ca1fb480517bd9480f1c70b5dca6c9c3cc77486a44f5c396215c7b5701a94d1ae442b6d5e95194044bc
                  else
                    0x131553761d53d6b00714661ad4c64550059635d5e10cedc76131d32665985f204e33fa30aa47ba9ac383a2c097af5cdb7a6689d6be799e07f48828260a1c508eaa125e62c8506b2ada0adeacf913a75b2ec50940889420463c048997808136d26bf142055e55506868e786294e752c38620746625503187208ddbf219957d0552d3ae0d2bbcb51d4508d7b12c3a1d7b891f1b7c0698c29242db6d3289d923595fb80530a90c82d48695317bc30f8c6c28c9744c96161461f9c0afc54808e89965d0c7e07c5e44c3204ab482fed5d9a19d898b51b5d88205522178f9217048cd4c89f4f1b56f07a92e0ca96cef517342e011ed694c66667de26412411379fc08a959a8841a3866c110566294148b672bc72e64dbd9412404270985e694e7430c7292e8d04c96b70e2275142c9fa02208018112bb88bcf9b9e651e02e2ae5aba62b164c406008ad2ba4627d14a8e4ded9312592f6c540d2
          else
            if b < 4 then
              if c < 1 then
                0xc7562ae69bf847a845181080574e983104f89969aeda916b3c9805d36b39a4d5d0cb4c45027aa01c5516619330fa2ba560d2324ee5cd3b709009a27db2c6805e54552c3476aa284d52717338f023a168983bb2cdea9fb8fc584bf6a29958d0f8b1c4e5829b75c8a32a2e43aa2d21956056b1b51a4d340bd95d4e16e552a28e8316025d4461e8be3e1d43e9a258a8a565829c12276012c1f1b8042923ba5d92853607216646ab96341fae3b75d31aaa2cc53e493a68e2a7b89e512cd9a506cf82398a69c35688814a85ab16662a86604039e7ce5d9a549ca0410195870c441472d52006753bd74047d82a197370b82133265e7d19ef0711b014a27860ce8199124927e720c7a8a8c9d4332d321770135431d6dd74feac7951521a0e32f317311a18b149cd39304d8d529e0a0c1252439546b9c4c0065da56575f9e500505a3541c6ae2edd0b5d2a70318685a62ccc1c0813542526b51
              else
                if c < 2 then
                  0x460035a8c04facedc8d491255bac280d96a408589f710a5af3ce4a94be9b49508642c0d2c1fa6e5dbb8a2079e32218005f1449d7a9d08f8364145022a1b3650c9239cb4284b446f3128617ba7e143b757622582c46a18a1122058c3d2a3402dc4020d28db7ec69df7009b3101309ac77108457caaa5dba5d9b60e2295ab2aa60d28164c91ec172d026e1df286c5a8616c236496a7bf48727afb08a72c18ee7a0024895c4c1261f8b517df3a4e44a5164c08842641c390193a42f1433be08ca06b59d239aae2dd770db8b742af353c21da7a3829cb0c99c9b02569443f5a51c8218c252e228b49efdddc64a6e9038a031b622d902501015b1b56b5ea5125aa14a1a1a5222dd46cac11d74aa25cb7606ae2b5cc060e427a7b6ee1ae1af9e25b2a1e4ab274ca00051f589980c933b65ac56f449840ec990c0ca27096f74a4854d29512c6d14c8e66423016263cbcf6f9296a9845172eb24
                else
                  0x6aa183255a190550c3f5960a993c298418809dd39236d0eb03dbd12f2910a7f6dc2184d128b828ccb3293e3dc40d57c74c824816e14f547eeec842b4e742b2aceb4217cb3b20ecabba4a081c644e9a5896ad3a1035b9b80d56cba47ce552a01c9e0c460079b7d1b4be767bc5551bd8bb22c2f700e6a6281d9129d70743b82ac3d45789dc0eae64b6e952b8a691b26389c8db7232fb1689d0b45f0af236316f315c98f0269320a92219e0788f2ca4116cb9d8cd18a12c5970c967e74a23141c73ab5ece3d4409d6e3882172448533af44384326795095552e4d347b258211da1738c3430d21a1b616ebf445cc1438894d997711c4c090c059d52b554161a86b2888b2201d71785185b10b555bc8234922a939b4935703e01c1882098e03b4b0a5a1fb26151c25321ce7478b1f0d39d4302522888cf499e991ec828e4529cc16c7825d507af506d433044a8416e3d493aa2d3a61efca30
            else
              if b < 5 then
                if c < 1 then
                  0x131c050cc5cd5131a9e0742a14e9f280060e912342d6c20e2e2cf3f36716bf9a66b93ab7c939825228a4ea1dbb7c1968366ef02623498999d7168b98f830432eef0e42a2c5530a96a64a0ab1e14e8c0c086aca010bda4e3716db428f5823941e53460d16bd692875d8cb2691393149e87054dc863528096260444811f8724c2b17404ea206374331964cdc17d4c9430819939254ab1d4900747573a7c1175d90452e1c50600e78d32d60da0e3581ab4da04c4505403465dda61d6de095cbaaae4a043d54f6948c50cd6b18e32b581a26a881128ad8ac76dab50b559f384c4d534aa847aebcbd98e72e4048c52026e648a938e921d5b31a1782389d3ba2122e46362c31ec911896e65dfb639339bd421922136628acb52d5225c1970f155b14268437290894e9471a0294c59141e8ee4856d0fd37a86c86a0e6c2c635d4c0b702ab742cdcdc8268db848257101a35227585d452ac724a8
                else
                  0x8a74fb0ec3147a74e8f0931f5310c42d4332d8143488f323e15f0f0f028df4a52986984a9a58864c2b86fd60ea975d2577098cb7846446bc29ed1984499c3cdafa242c4fd4608853d9642b2dbafd5430958f446351a3c64882978e1d3c5943c13d9e5e410123249b5d709a4689e11c168a7918c957a99a484210332e461625f4aa26872c1b5a6184c9d21d13305895159cadc0aa0b27b0c3013d82d27bf395ce157a9875a6d0ca1d6d99e3e1808e3601b38651de5d78a6bbe253c31356ac298168ce4978b300b91349111f5c40678cd0167b72dabad26e5c2cf0f0b66be6d1523682a550cb8b4b283068e99f4f788678a967e3429cf56160b1800d3a20955424ed58896815c890dfcf8af270f0e3ca0dc17df3902c653ec09eeb128e191b4a6201c6d12ccf806824c2511ca17706a8c722e6da74fa04b552a3032a1c55973053973e3ed3d90706107952e3988492a4794e08c0d78f8c
              else
                0x330514578fb492ccfc45ad16b30a4d29b9e2ad31956d98348651b976fe5c52d7a7837542d1eba4cd205b4665e85102579aa60362e861ad0d0873a124aa4e4a03056495c5bd8754c543c3093340ed3023ec02ce5e0205f6b29148b24cb3a22f814aaf759112e1580375183b45ed52845770d9054b63486c34ca84cc2a2384ed8ca82f24d4ab4e53d53824d10cf825e5f408082e7571db2105aca2cd9c0a324b578ab8a4f0aade2cbc3cad38a1641380a0ed83752dbcb43cedd16295914b554ad782aa21b822080a246dbe003c3d2165af92aa9dd3738016207cd50b9492dece9719752214170c2ab8b329a8c8070695b19675400b8d5a2ad365509d8b35dbc7306bd8a3490df35253b690296c0b070b3478d82bb946ee413aaadbda2edea80ccd20f9c9cd9f924cf2910c8dab3884d41af2d3264380b10116613408cc9de626023040580c42a4d098073c384a126751751220c4e89ad4
        else
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x118639bcce132123c14097323847930d18070c1379f36b95ab3653f3c3c11e533911347317a32a1d6429b1ad2b6f0138786154d442de2c3bd5cf425c054df3a8c2b342da3c7996a7be690e33036a22b84e2ce97b34269641328a4c01438a2f58b314cc4e3982b9d3c4482b9db682b05ae687d34e5513c8e927c629555a9b82dbd7705970b391a7b98c6130a0079c8870fd95a137afa85548299bc01a1f9f1c9bb94c0e8d698092f432eaa63f76eb252990c6a65e0c194448e0331aa5676315c2915c0825d782b22c5cc807eb602a8248e512582a563334cc89ea024f143123646325aba06881904e5b27bca010f1506709545d60cc001a385375aba2b6a2198896d580e40b9f4e891344472c4b5308f9b72ae1962c44bc4c092d46c01da2b66e09c7314dd00706cfb30450d57aeadfda595d0283ee44c14942602430aa8a40f8db4a752b01a901a58b96c881b92df2d54d8d2e44c1055
                else
                  0x5044f6050dc3297184c4a98001a64aa335c967a803829ce4f3d85574d2a58b2c08023ed9c529f74994381c9a79468aa460f23c696904425c9691b137a4c76f44b98ba643c5086dc1866360d77aea552bef5cd50a6541c62a018bab14536005815364deda34e31c9b243a7499c7ef1b76ae93c603edd578b570faee6bb6877d82f0eb2236a011f8e6a9dda92aaefbc1410c010a7b01e735c20d997aa4bbb4a44b5ae50af1d00ddf2c29b5d26eddc325424115252dbb482963f04ea1b7436a2988c50dda6a7dc8e9a490509888b20569430674340bd5e4d3b0925a7cd9c6e8545a28d513c2a75d977a1a1ba29d49be5600928b8a480e812015081c481afa05d3495e8f626503d7426f15b89d7555810a04a86ee8a931ed4a43256925f76699bd6dfb601591035779845be619b45b604953969010b11df19a2d47400c0d51342a4e21ab49ab5547d2a934a8a36a2491b5750a3809241c82
              else
                if c < 3 then
                  0x60bba31222b51975b11b461a81bc1a10236b19a3a564d842d0169db2da71d82453347eee808b6ae0b6915109194f4696640958d7118fc4580df3d297d7302ca1686a6b06c34aaa6be16f61d9411903e4601a397cf680abc8508d384913e3982ead647cc2857467c73d305b024e2b2909696b62a765c15f5c7321c75320a17279f463818f1854851bb58643114e41d9f5d941b8ca4b01e0c85d404e5b69345c818262eb1b4d6f50a262dd840e12ca668108425747864eed51c5b21f364c4df17292141e9caafac1aadf595e84e0275766163892e9671709aa20fae40932e23ca4218443ab2dae56c9d961c48485aec128740dd2d54e5d38b0c30e9e4480bb320edf49b918e534a84e1115058bb62443104111a050702ac7bc8cdb47b549138f18a81a298a270a92fb75d754be2acc8567d46bb7bb7dec728c52b17a90c3a26b54d90c7081e3c70c820e05dcc13300d6b0fa58b9478880
                else
                  if c < 4 then
                    0xac9976888e42105452b9c05fb76689b936365515290c810b020653425ae5bac1028f2741e0712067d6741df588f39ebc4626ad79f4099ac0425e07a55eb3b27534520212152a2df45637838c8b44b41488e79a7b259b2697ab853216f42b951754a226d380c6255c1628e0a28746ae955d23c582ef17a06d55c6a5a2d05c3c3d03c1ce006ef858d686c017287102ea01c1958cb4ec01929a84932c52722ee38c8602fe084c09038240b15c009e8a20c1a84a0f8d256524cb059324049d66c18b091bb98c7db9c209943078ba945ab3d6258e50b44354254b20a611a5292bd48cec21cbca86231f666de4920da980b5588943ac0b1c90d223649f4317260be6d211148c5092bad62f9d2a8cb1c44faf8e5c90ebc4a42a451d5dfcd7aa1bc26ce084d5155229bcd225c049a7c581381c04865b41650d501703e0d57ab932950e4a87b166d34574dfbe2a50e9698f098804d58bba34ad8d
                  else
                    0xd63b2b64628354cef15a0dd9541af142c1c490cc7f48d568e59794b2868806c580ae74a243fbd11eac8e5188292642370e0c755942c6091c0e985bcbd82e3b51389ba49d54b4c80c80d62a2d62a8fbd64a9a8692c458d554a0a24ed6eac4604a5600fa3b1430d627602e0178a66ebf06f9112c0edad6857c7c1a075c197f1ced60356dd4b1082a9b09c6280e6e1840626d943f36a9e116582a409ad2e8e90fad8e68625a4f6e1a2071f8a694a9000470db8311179c7146bb1b104bcb08f6c4410506a59220b2ebebd599769d5dba97c0c8acd18a63358709a96de4e328200eb55e8855cf6a1b5a798d33908d31b2c068d3f1ca47be65a469906a9996ba5af12f86cc830d8299338d95149560a2a0d9a55125cdc5ab584520b68e012c884156e93b82aaa10622ad2ae1a7839264dcb571e3e412624aa301282256369630a88980b1aeea6c83ec1fb9214ed434b6d4dab6b5e2baef26b6
            else
              if c < 2 then
                if c < 1 then
                  0x1018ab64aa88abf566107cf6e0f17695913c7641eaaa9b1d5164dae515ae907adaf56027ed1e2e584b56006bb56a0c3d900624c402d03a20ace200157240684217d57d3865d7d4e9c71856b982e41b3d576ee017436da9322a40989200ba7068ad55a26d20869a4a5b0c19b20941724233d1ba985e5ce6a611ceb682bb04b5ea5a8b4dd47973d749441e9b1192a2be2ce12a9989d3839c0809eae6269e0ae843741495de12b5da500de0bbbb1e59e73263572e18f4c607533524c65dd80b262b9506b154e99b0a970d01e7e66c1dae06256053c53f243ad5cb2b9cb3a956f054f16b87a6f07045c503cc47495172d8129069126565eb2dab05211c088257bdbe9622312510b37cad3927d354949b0ce864e7501b2ce80dc7165bd1aa50ca720a92a25226536215501d2c41446817ac33892ce0d5cb9a18bab5dde820d42717107399a3d647b83d349967093872f2214b45e70d30fd705
                else
                  0x16edd50cf043760951b054b6f4e9699ac6570239d7f1c68476e092b02349dd6ea066080b16369530b4598cce5f6ac46b4683095b0489f23bc11bc904f960927184db79616309306c49423d78da21989482ea3a42f694c54d49d3b465d4e0b011230900d4d6b514e16aadb04d5039dde48e2b071e0eb28742c4934f1a9a7315b0379c741a16a654be34b154d4f5c6d96b758891869a0987813b7247178b2e16730aad224d54d4d5d76dc4237e49e1248867927971ed2453a1307af52d85465d9387123d8bf1181b627ea8f2adaddb5b648c65749390c0f524d16243af5e7610f38456ae6a61b1050f57443a8cdc3931e8384060a3d88bc43e083c40970daf37ab15f2ea2056a2bc3e9105b7691baf6c327ba9ac3eaad584a825688abaddfdc0f6dd8bbcfa3c88f3c61d688b03dba266a30ee14ab80543498eb4136969d8ab855a0b7837adc980c6b1a8770351a91c623923931b490ec46
              else
                if c < 3 then
                  0x9a0ceb90abc05234dc9048dd32a4e00b773250b394095bb3f202523efe1999459e2a6682dc7554994c783120934c0a8c4711a810e2c5af6b3c06096345970b1dece86ceab5985a1be20da732645efa6b2229a5b036d5b4b3a3942762d52162d91449786ce30945c6765edb7508910d3723048390079f693ed0e0c38b5bb4be0103c18a95c0dd702320df134afc1310d5d260709d49d5f2151280f019a4a540cd205f0077c2e659140e0d4363e0ce015ec01be2961c7cfcedd6431ac318fefc58d32358accab177b5c5cabb1a2822b3c51f422dc12817ebddbefa19716be3a4a4ed03f1081dd54309dca8a803d2b250c88a0f1822505088a8020e3c451088eab14ab60374607a880ada2929caf22bda25b0cd89f7b0931e63397ab4cecba324ca65a135839f82299187e20f3702d94c9b01a4301c49e34b97a353b67dfb968516ae996a38d70d424048487dca268401ae34711aa5dc04
                else
                  0x1665404a5a80db539a516ccd84c401988f681253aa41ebb0ac3d3c5120a81e9d54f355b2c0bda374da80e8544402a85bc30245be0b58637ac65f96037ab0e416e288708418bb96de20b3596096a1e141b112b533d82c325aaac4522642c82306383bc82bb6a072bab642a1550eeac17bea5199475228e6b744936c3478972f0001a151fbe1562e221d04736868a0c48a74cdb9a2478e7840a4d2a3e01b306a23e7299ea8883969d1765e527d0e25880eac58028408a18467a8c0e5132207ccb5a4f8e0db6817a2a10dc405064002867d987621c9082b4a43026a4a8f54a62d63c26b0b1cac4a34acd384540e9c512d239c96cdb2402c0ca966027d358c863daaec4398d3ccc68955900b11ae27911405fb8ae64f9362f574f38b8b38aa0e007089192cc4c8986aec546f5ab3c7ee1d271c4ae400630e2320807b40e8b05e60d99caa25ee11bcb549f1d24b1d78758bd7b398abbe9d84a
          else
            if b < 3 then
              if c < 1 then
                0x11c2423a0c3b080709bd2a380257292e2f7f728013d2441782c49354094f9303027060812e0d232c5145439a2d989c2d86e1651d1712b9084f47295aec7caba4d9451911b85b0285072552bb22436612a48ef457c465548d1262e6a8638b877ddab7aa1a056d156113ca27382932102074e44b184940610f2d4cb121a9cb7344341a75c0f793c1010c9670a8418e86903305d420e20934ae69268d964d42c52d194a9b09b81622c46dcc1c589cf0c932a5562e3843f788c8505605dd4bd2d9332a8cb2592dae17a93cc9374ea8145000bb926fa7b96b5d1164532dce5cc0c54265aca39d71e394f29d3b9e68c9f4cfe68838448cda12a185696671400cce2b64c054f466c11d6aa2fd4287a290a8d4e9e75820906b69c148d75d4e0531258777d132c092c3823641044978a16757905e0c9ec12382da9c437a490a62d60586b5daa582e9b47cbb0578c04017bec5d2796655a3af543c7
              else
                if c < 2 then
                  0x156ab74f5100226618a540b0b5ab53df0c281989d782669781244237ca83dfa642cde2c9c29414a86561b159048b6164c2cd2407843c55d3b5dc149e9e0cf5c69e063951e3bac5d1b20d55eb54b1d139a872c070e4c415a344e093ab6ea5a129590b515c29572eb985722f454270d2f87501a18571fcc64689de72d6330204524440b0e86936018372c49ab39747b26960a1f46159961e1cc8b095929072722d6b41e4bd3819c4d887ace0aed83315d025d05a86f9f435aa50644475a645d5c9be70c903ee62a26409227793203b46887c05b0d439ae841c347351907b3a1bc545af3d3c0a05abc564d9bf70590400619800327d32b02c5b5a94a0e74cab29151d45bb804f8d9e00a2f74e53c3401eda940e8551bb1aa024f7ce3a9d19d44a8b57836b007444072cdb026ab9e213a89c72b5689b37c6b73155f8d5492c0436d0f367a5540c82bc7d21108eb36018ac29970fbaa70105b
                else
                  0x105add3401e33985cd0779343d75c16d39805afd82e3ace020f193840349dd1e318515e40895ae86b57c0001dc806514f3268e9512ea04160adfc12e591dd01050573060d0112de456a720ba86252e5e74eccd53f317ca50ed10c4366cdea668d9e460d448308ac906d09a1f6f118900839740b580e178905eb04614b476c912511631b35a5052ad06e68210b314de8ae9dcfb57282c8720ca912ca9148f3913e8f61e1f6add5348aa22d8664aa2a8666ad96a229d7790c8ae220185a4146e1584192ac0a96483a47a39b561ac273140237410d89cb069bd87eac8913d013cf96469df821e490354e593ac80e01aae235f3b54b4f947e5214414532b90df41b064e0f457e112080635b6a22ea35c2cf385b64187016dc28576095b310e98f82d1ab56b70a4d08d53233ee04c80089c3c7f016456e38c3108d5bae8d69c8d7efe6a7ba11bc11872e9458095d27954c15466dba45710436
            else
              if b < 4 then
                if c < 1 then
                  0xf63aa440a84634c0b5860666bd653160c80246008d15338691514f377a707640c2b66a22c52a00a4c7be19a0e76014c4890ea0e1226b296e8df8112ee54e8b34a95985d7135cbd227886ce04905074648504b6bc0d1d9106e580725d1b4407a0268e7ab4651045d21ca80bfa81a6c33f79784c026a8d57693c55c89d9a8a82ab26496ddbb898e93394e1c22701ec0b2209358cf0aa423087b2bf79eb38eb205498bb0306ab0e2c5d817ab1f014b5229193eb57c5c88e7910888dc6c3accde1f651280835695c9bc7cc54025ca07a8de39447824b700fc13250fc6bdab7e85004a2c1654f06300321c9d2d4ec3646799d650faf51a6c4a3778dcc33028579b3aa86450580e1124a520b4e9080d7a9d300384d94773659410524a2618c9fa6967d044a3503cdbeb100d3211236ba5523a3b4af176c489360849b92400e9d6162efdd1b6a480909adc324e42cdbeb66812548bcb2774247
                else
                  0x552de98d9a039c680af1f767d882e15a00015b9c752502fbb052bd7801d0c546570a0c428137a5eeba6aed42b32f6d8ea465f2ba6883cf10bca2da62054040f5ed85e09859bb0965b46c5f31721a007749093a76a8a011c6513324cdc1562aaca072f629661444100c7ee19283864c5c928091c0cd407d7a3a27e164cf9d1a5c56c7284f56e5989a2accba13604d954d18336651410aa7ce60a7707cb5cf4e3e98cca073edec950e9d38212f1b2e48211127d65e81505c480807c4069208b39946440e143d3918c3cf18b418390504c42b3298e8c9d210bd04e5e98645a0c28719cb96155090a54ea90845e50b843404e269e0025a2804c8e0189984ee72a8ca518608a9a9f335260a06d5012a244b0ca938d0fb428a4c4e3613c460afc012959b88a087cf56d125046b28bf5c2d7553e1d2023031a861f5650489043ce467d50aaa748155cda9804c52b262a480c96d5ea1c000c6b8
              else
                0x176e030aca536a70245b536aeaba74a4aea0ba41a744172c071272a0a64e4b3c4069165105dc81507ae2f2e71e542503b444ac8c0d1e3a234aed959ef9c881b56756a8eac2039002ce492685f3acd6d84159acf3eb56b8bf0023e5731a2fbf1ac3070eab161122a851a4aa506b19d8d6f2e644721405669600e0757cb42152e68520fdfda6ab23d81c74e904f1a28a5eea1e06b41e524c2438a9afa5825a52ed93a24d532b59dd22b5ef09251a4584e1ec9f54a5c17bc1d0b7840d0966356a102ea57c27e49ca924e04b26d5ea2bb07c6b0ab698012580d582520d15a754ec0b11a997784050ba870bcd2c6c95baaaa239691d81e6a49ddabad4e1612c66d927680b68efeba38f107db2176ca0a111e11320102d844ee0846ce1911ab00b51e802a86a456cb948103d0c62b934b18e1f3ec8cd82251b334446f1a0a14cd20c311028e4af10042d0ab6b4d0a458c5088429dc2f2aa93b5
    else
      if a < 24 then
        if a < 23 then
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0x14cd40a6518dea9010d64a459112aa08bb505ac3269598828c5d44c02d81309a4828a7a3c8256721aa204d56cf04408260aa078e2aa479f64f45a1635c5973b5d0025ad94b44aa623a1e263a0b04db4a36b805f2aa5817bec691758a58b98f4232eb6b57d59841fb83b06dc80a29e1e0a8a4904b3e130a3628c60af5a1b446623e44963cd396e12321023c1873a7557f19b55aa86ac93746449737ce56b22402e1c5de197a608c11e90bb16d6459fc032a9360a9c88b8294af42d87526758d4eb455059150cd0a289c60a793850817754468ee4f873d4ccaf0c7625e8a4ce3bbabe048c0ba1a86ec5a1f9e9030b586198146f86d4977cb488c003318928ca23ce553d3e182bd30f4b53670a523685174f44b115e96b22a2b35dd21aa8df5baa34139a2dd6a44839bae28fc79588c509c02b5e9341195d3994da4a60f155e8ae61dbb838104511802100ccb2f0430a056cd81d768f6f48
                else
                  0x16daad5cd2b32bac189c8b1ee19782ce3e603ec035f5db5b78ed2d6bc2db4aa31ce2a62a9c095cb42cd80709312404888291e9b70732199049111105424e05a7921810d669574be512082f008095a541002ca45a0043c55ec645e1b22927572cb9720f1e401204e53bafd5054a0ef8a1afc55746606c588a0987ae98959b0e623e7879dc370566cf54f49da5976eb5154d52bbc413279d20a4b5ab9ed0485919900e91aea06da984d29d2a4b1a59d74d9345ae8e73b587848c4cd13d19f091851cf4b3f04ad147b582825a54ef0866342b92a684a59702bd02ae83403f0cc4190a94a60911f269171d226b7092568029a7b401a47a68004d91022b3093dd4a404a43302045d26c1afc24ab4dd02a29a090538b9f7cfd708069dfc994a830d3d1f033ac35f1ca6c9989a8321280e220b68e8d3412534c310c102be935d0af7ab22985312c8d46ce84b38dd206b29a3acbcb0eb7b5581d0
              else
                if c < 3 then
                  0x1360350812001b651aa51b19351b03cd5919820c83752edd08ca23db830ba5b1801086e9e8b66e699d8b8b5945278298044f9bad78e26ba3285a9612fce3f651898b78d2d4d3b020332e6e3af3509e5999517b7aeb0b6086b495a6f31a524ab1b8686964bf48814295759331242df2150cd8b64a8243c84de28561788190d1a790b6a16510735fc3961a2339d298b1a459ee0594e6886e2052ab56941596ac4b0934554a7b445338c9679daaa6e309ecc60aa832c562b5c650121269eb8b5105495233c2c9c50d6464116bc91b168132ecb040a03f2f2ab2f0ab5889067400e9b3e558591eaae1ebe6dc80a638975427c99e1de05ad3cb0e9e59acc7ed029e3b6c5ca30205ceaaa0d255d56d3e1496aa494fe3cd1b01ede473651a00d619f862108b10140883485848882064eb601ab402369449b02f5c2434cab5d3dc420762b4c96b699bac969bfb2ea2369c04017b045785bf4dfd8
                else
                  0x52a41ba94e586e24ccbbed6441701d639982ce1f9e7d102302c7a896eeabe9f51e1e717eebd8106b48452690980259085980202985a11a22141582a80d25be0e2925aaad8d011858d4e7288814c2f1ebaec90f58883c59e11dd10b343a03068a8c94050bf8d1825b2af8caaa60439da829757bcb229c964d590ae75aa4002ad50af69dc00f813c06291c0b8259d92a8b6411797278b8c5ed29b8842124b0128d705ea079168f101555ca1414c9b00a6865b6118690031154c6d1480d7552618322d6b7487994a40a1eb1829a3a498ad0128b3004308e5136745481476a23dc3f3c4ba7d126b83449a2a9ed8c31b3513d1b30994a6564035752e89ab8ff0282468fdd34e84cc48e263208cc1c1226c0b56928f815f20bc07028a593b4180a8c547b4ac008952ee8399692a8c9246df5712427538eea23178c100b717af3a0a9449c7c652487c06fc3a641521bd408ce2880b015072209
            else
              if c < 1 then
                0x78d3e245e9d149542bec081b4862b4e83a032dbf5a111978c7e8a8b146dbb6b250de5481ac008da9ac3236556381239456706b95b09a431a8c0a099448d3092225a4211edd788675aaa8ecb4762571a8e6dfac83320053acdb5186c0c4c9c1df52967cb8136d874227469949f2164558e6a0b151971d023e01376bc0c9234d49138b0d5310c5ec80a84c2575149bd561d537995993e93202b93e10f0840c435e885a2052ed4c287f7e1a4ad79f17217a72fb605abd75622c38cc6e192f642a49a08b074d126c58e74e33056c53380da25f825a5238e5cb55695e51b128ab000ecae82155c2dd27714193046b5f490a8bb085c007306e42f54c075109157cd6ea1baca0d412da926e863d3e24438e5791a66abda1549f4d5805b111d3cbca54bd18d6956c8a46ad18f9cc9c35bade4c150caf13a8f2f8a347df487a5da0c62e8c2d188ee587a347bd5402f505ee9307b6e9d9a373cacd
              else
                if c < 2 then
                  0xb2d3f8b197db171663ba50e65d06e5512a01c5b86aa1a1d164e8b78f1c8187600140b94e4c211118201c44f4343504d7af7c12c1575f099281a4018f135646eadc934d06444f61ca24ca190db4b672ebb0eb472d189a4a86483c3962f9d023a5d4b14184b80b24905580a87302939d78148874cfe2be20c93185ac6b2570402ac41011e0842645c3e3e599552deac0e75e379a091503c60c40092c3aeb0601382a56bd82232856475a3174eeee32c0b209e7d4659f521cf34281051c7a9058f95407c2894db2d5b04a5912d9cafa6380a990262d4195d6bc0c26d847532f2b2f61850107d34f1b8074c551e3c4b705a24686658e72c6f4b7466457300e604c13090f088574e8e7a9cf24c673d14ed8282c4c6b17801b808ed1e806051cce7a1c5beb75acbf029e24346c90585941d9086e09d22d3493c2d5c08ba2b8f458b7cc1a62656b4bcc434b5b68c47697290630d17196b801da
                else
                  0x35412131673c9ea2fab11493b02918ead882a7de1566f1c78ad60aaf804d44d446a6712c6405a692de8b426967b4cb3074e05ce9a7a3b3ae6589e822305412da2c7b4d49999f6d08f90b68911d756c044b0e94129e6849708002642a18d6f19421bc7661f904acada802484681594eb2e529d83248826d660a917789cd9642424973545d6f310cd04983453a00f113f6c83f7b49e418c381586ec641c18c19d905760c12f61210a5468cc6aec4b57e39295809e3209098ea4ba3e2cd30e2f24588e62586bdd819461fad3f7ed0fbc380588870a5c4f341ce5ae914546da25bb282aa39856d881f5ed5c6331bde84103b217512c29efe8260816122942420d8175d590b408d276ea11576adc32a0d8a45aaaaf469f6af4f013da83a350a8505110a8bb02253bd64d526cc0e336d2041f144db415d82b99633c1a14a0ed49615c60d9a42107817020996f68362cd5821826d1b010669c2
          else
            if b < 3 then
              if c < 1 then
                0x17c31032409cc01282a3ad216e0223c916bd09eac78dcc5c5ae1f089b809abb181eae06e95d38054c89aa6d3c402ec4c43c34fbbbafd391520001982ed3be240670840409b46155e302cc048fb6a9cce00b2742bf70b472ed9d50557e4182c625c350c65567ed89259e55932563aad878866968d827c59d69f956a42706a85119e32bded38f3884d787683746e4832beb0d137f321b6994479c7124e2eb22dd46961ab0a5766c16b7116b94c6454604d5e09851400a145d21e64dcec6384288a3c0a30b36c139b04857cf86d442300fc7aa664020f509155c4048c08a95c7db894d4880d52e4ca5657185355c5396589813f14a9e8260320ac226b696bef20036eb9c6e442388d058e0a839e0e90b56013e5b05bbb160bb9e596c1a46e392106554610e680608e4e483655abb0a044471d74228524c3c010d1d21a2d6a147e2ed897c70d3e270cca3a119c101f8071b5319cdc936558c
              else
                0x8215906de2c5353f032354c5d91e957952e0269b4d60f529a62dd66a024200a8dc2b8036a87929ab56470935a6d6dc4c3f1e2a4635c0ad2f20ddc5121c2eac2138d9b75c25466185b7b7024d94a1b5f2b80d175a5458c0ad03411c6deaab4a980e2b181d81444a0d18ede558ab80aa132c2526e19204012810e5d82ba59372e0b9895f9063248c032681072ab623c84bc38f78bad05c0ed50a6f080db98d4f3d331241116dd519687e6de86196097d5aed59ad6f2714b9356acd151a9890cb5436e5b59121d0976d23ca0d42387111ec360734f8e6cc6b9d1ada3583025ad51f3e356a57559f9c4554e5b22f9912f64a0024e02e2f1561f0a3a55d301511d5ca81a49d7e031997863b7f72e1f3c8ac5d0c2ea913802a07032a53ebc6afb8b3708ae78503309d78a8e444c9c1b6116c67c845429cb59986b00fa30a14da71c2ad806510f8fa6395b96a4513b6b2004216d00008e0230e
            else
              0x64919475ad25bb323ba7b0d73a30885da26b0d8045791dc1c6df491146e212b4dc538e426396a6ad10a658c3e86a0e8578d214a0b40d0f56d86a8141ee8348108bf6ccb05b249019c42803da655c6d3bef02b014dd82b332923b7b4e91512496399614d354e2508432a8229b8a0c4f02e57289732d54531abae5c62c4e510d21a5f59b999c5dcc3985c218a0c20d08ae823b5a3df8e8c2ab0d1c78e36096203720021e0555c78d4138b1608524d116d67aeb411ca16cdc5b34f7e5385812fcd376ddd38d5242d8d62683211a0c38e645c25f7b00030f425eb0992c8c16d44334c434b6c0969f4aedd8f36b8ec91179187335c4d71b111e09210d444c02eb1886f009600965631007438e629341b4c4e00a9dbdf92283d28cf0114063800e6f3400ea55524daa3955b4218f5a35760c57d020165885f9a1165cb2b3649c1034c7d81805da88c252056cda2523e9c4338a3585e3089d23
        else
          if b < 1 then
            if c < 1 then
              0x3c4a8b0c510f1466751382a7ca8e0875706ca0a7448ccaa1e61790b97d984aa26bda31591dfaa3593e32d929e5b1159c2b3e65c0c2ca969e19635745ab342cc5f0540648da9aec3b31b4ef34bc7885b8d2cd934b485df70b020826fd7c41f653343f40e5964c93b9aa565c048770212675e887ad1dcb8ef1a856c81e1d40a5c0e22a60df1e04ba062009d664dcec1b289347347074e023068f3d0888fb7251bc22761c8a2519b4770dea2942181b46c5b2f44aedb9be2824b4e15a33223918214418c34b4a8452c6c95a06b9d271d3de253b04e5daa153aa4755fd181689076d3280db8aa7d30ac4b3d482ce343d5d744c0252470619a0a0cdadbd8150e3f3c6a7c6b2d5b5f8054f547af69de7c390d8a531d8e56ba7457e74ec550fc2b124ad100652a08e54fccba36248008b38202084e2405cd04502316898c0c5b929b48fd8576e30b593845d7a60722087e01d6c56ca3a4041dd
            else
              if c < 2 then
                0x17aa3706300c476893c21f6c34ba691f26560cd861875d9a08357808c507355a491ac0ac05d535328db430dd417a1132ab8a84290e5e58d934878cc084230952b0526e71b4135584817c1e39c05568428f62b8f6301f8f2161710b281c33091aa9c04f8938363914f882a6be1c8cfbd304dc5136ac01b24c0cce67262a558f9c35586c5d60f6ed348d39c159b2d608bcb6c370eea79409693cd6ea5dd67e6ac5fb671e0a860ec0b866c0da988d201b31408d2856caf65256ae7816aaf0b31b3c5eb6a461c81e4462a1907bf203aa97528cc86e58bc36a41c61c8d25452fc94c9a544853ab51457a86eb185055a53e4c581a14303638417a06535d859942c8eb74eb8c75343d29ed93cdbcf9d813865483b4be8071b71ec618c2798904c9d5534502c377920d2a95d8c69214bf3b6f006b14225b2232bd184f0a209cf039202b0940ac988a48c56534a2c6fb9681ec9f1d7501c7b51e16
              else
                0x1490b0b6f5a9e0d36a81761e8520e5d1111b5969828fc88118fe4b9ad32e45063043fa2ace5fc151824a14701a1a626562144cdd18dd8a74516952ae8d7056c695a77a88619860d2d8aa40785956429c19791bdb1741b433106de331c7be3312cd23c32e971a8df3008b5c352c30b934f50421712e43fa6708870ccc046ae21cd245786be82e62dba44cd150d259ae56ca83162a695066847455d34c180c68524930594f622cb0704a231e7eb023a506d931b8096bc54049d20cb0b135cf6c26531960429305ac9f1590d7e91ed2824d5468f2a68f01254d30c5e68110d0cc844196afaec1b545a3dd3861329cc98216c67cd48c0a66c459446c187584a49e7d2c3d58676d0b5a50bc86641107250ccc93710908b87d0972cb903b4a8e39d0336daeb63d2996e0018f3d7e1dc9a64ca10c7ae326aacb383c0eaca0e74114020e98c8a92854ab79c9fa0fa00fbc8a8a17e7a93e1f3c702
          else
            if b < 2 then
              if c < 1 then
                0x8e49131620c5468c1af6f0e60da0c63953641a0864d4a41a30282dba9d34d9d6099fa6588ad6e04f3a707982d6a69a83bf3cb4090a9da60d111a58cc4854b0bd4a416141df2e588ad2f2a8a9336639592b2f48350a73f896cdcea6e8ebf00f9f3105328347818d956c4da143875a8eab6d5b4391de8dba55434053d992130c24d3a007954c19ccb56f129ac0d09d0993c0993cbec0aaa4c7d620989bf165a3ae8a9c72b9635aa010a88ca9e493d216c538820591d3323a8cb14100c31806aaf9e31b5388d061f3d5d88b630c58a753d2a333503a02b1f027933d1c4163c5119255dbe882a887bed63cdb68a5a1bd31f069f26b9b3af868112f0241030d6bab0ec7062e066a29254e83868c705753986078fe026b82945c9ae0b4d232c203925d90f1c3a61f12a5509bb30e99505c1cf1841a3a2869bafbf428987a4c119bc71fb4b8d6357ae0c30944c98dc3a31a54a480c0f2b38fd9
              else
                0x7a75e1a95cc47c6e9197b29b3aab01e336ec695b3cb4086882020816d473f26085814f322d9ab552380e9694a86645418670ba4086132e08088417b6d322b800522654d6895c0998d328eaac1492c86852892376b664e9a38c305f74601b72072f5442431aac26986f3d58726de1d8123140254b4e275e581df78c6482bb54e02aac6726062dd4638927c6182d040588822d1494a292e90ebf6a6c7272b54e031a02ccd7f30a9e9095b9a7625f48a6c06019a6972336b51256e78e8222fac57b3286b78b3c4299e243a2068e3a100885db04f203e46424918ad68ca8b22d3a8032cc826ed332a6ce90d9e5e12308f215b6f5c83b29361466c116af9d26db20d6a9581155f4a0319cde4c22e8cb672197744d4d738ece1e96ec12266c5688946c219540589b837670d873ebac8a1972432e54cb0efceb69946e8f3e7cd84255f0394f68395463e4308cfea8722b28602d79e024e16e3c
            else
              0x7e9c10e38193736c14aa54c1b102986071924819a855aceb92179574524b5067240156ec45ead8061502a22ce0f70c592148e9aa5489b7589595c3f2dc2ca25e2588760fb1a62e65c2f601835e4e64002e61df6129ec9718304b8ef8e5aa63d4884081fb0aa283dd8c797479cdee5469547cc849e7d3232e24369813c09145f0d80d8303a512aa5546da9f70a4390671b0085e8522f34b83d0271a22cb08a0315098fa4ad3cc87811e215aa54d2d68aa9a810d9cd6ae169a482156480a96eb84ee80053f5d8165a1e12962ed38924549ac0a0ed02507160e187281224a4529915154e4e016475a555083d425206c3670fb2d9d4230b9faa6235d159ee1bbf34704472491a1a9c96f85520c8532d0e6b4ba28fce8c92d58a094f9c4320ebc6b062d8793a43d2e06e2b633d7c1a418d99817aa037f35b814322a4f48bac9a8e3545b72c12a50eaf059343c3d522adca398d0b821a1e500
      else
        if a < 25 then
          if b < 1 then
            if c < 1 then
              0x34f896b568598d3d907aa7edab52955bc901ee18b46b0248010b5c42f233d809e4a84c3e9daa45eb999e44491803910a9974dc39ab86cc76ae43b7c15216b20dc535d0d0af20324de5cbc29c8b61ea2187de50ae48f4638796c2770849694a651e5adcad7780d03676fe09c6ca2510a17a7181c8300b192a38a2e850397755bda145959ca7144bfa12e2b0b30983475768512b1563aac686ca8695e276424042721d0b56c8550ab0419bd9151037ae2c39ea1482842f6a3df8f4eda253690c9b97d4462078134bea93351e9a9d63e6a8b09929690af7d83840fe452a63e31ab6aae4e92754c44172aa9bef292464d89307afa48c9245b9d5b4271fbd605c70e0cadc5899dbc50c5ea16f35daf472a49c2a1969a28295d896762ca26c884c3129a2562bd1db9b22583bb4aac544f96002710b150cfc039493a7805e6503f47799491c75c04b87dc561e48a2f9ac58be34f81051412f18
            else
              0xbd44c2182a5d21347ac057130c41226829a554e041556376f71b316d0953b9e2e7dabe1a4055ab4c077d4ce9617402de6b3e891906c4129e26549682e95a72fca034d50f285a0efcc14e19cab4ed83da2245524a44fc89800d5c42de7153c7133316e17aab4523c354a5a264c500568c5853691609092e7dc00bf5d6bf5cddd37674e4841e68427b02d6c51e32553270274e8c9062f321913d2ce8b3a84ea5ba185c3509e2025900b268e043239486f0829a512fbd6c88d3b4379f006526289be5c8c9177de2a74a1c3e6ea4605169d51108a1922156482eb2259157328d9c7e09e05a95675f5c08c909ae92d37660238150849201463144b458097aad3126ccafb591046305cc965c80e4a86aa1aebd332a35496526a5771ea588439e179b5c84192d21c2bee541039153c43af0aab5a3155b68a29102771393837d8cca8bef08620a8b390ce91576542516479c473e76518904c338
          else
            0x7d2968a628b33b4155d42aefb56a486b682c42b862a44480f3c6bf3362a0f58a69442a62f047d4675896adbb8bd1971800510c94c2879a9b806dd10a1324c05e144666d3ca26113b73ad605782ee4dd9320b25bf20ea39c40c365005caa20e578119197468c7ce35bd2ea24203add9ad2a2337542d3491520341ef1334b8dd7960b5c3baaca8dd8327890824aca90b8a2cc271684c52c4444fad70b95602c9552364bdf50aa798aa08a15be7d4817c047ad0ac44cc0e02fd10288c5d8778d30b42df8b1ce2b2f88f10be7af8f544cd8b95a901dc13e3acc120246cd46b2900271540548ac212246e9210454fcd7882fb302456433acd9886b08e080009f868a6149246287439d01350765a65c8f221d750123c6a8861146cf99415b45ba02489d0a8ed2e34ba668d2932635b191a6d72c043010295815b519a8b171655606fa6a4527a394a40e123001865d4a48b83851ac2e04a03e0
        else
          0x9128d4e5c780a03d06f3a322a908d17097af291e0e2bd88f57d13cfe8cb273c421b0a478c4aceee05cca8ac2e6aa3a94d1b87668ea2c0c38fb7357635d6ce9e9d40c8b58143eea33ad1151a06530676f279f4cc0e97004e9c63f3a29153555592b11330bd083973628d9c726ed2004a6e3b8ac908c7b5614b14b304c2890085b31ddb2717e205b0b4ad25c812dbb2c504596d112e7aa01c114e47bbb92cd8584d17075a5ea1eb8b07c52e5550910a86b94b795353e0205b54b2255743cf2a534a3871930fa7b1128c7006570686c4e2c0eb98329c0c4c018c14cb9914582947400d3cc2d966c4c4426e56aaabb72f33084cbd03caed519819e40a4112848a7dab6826c4820a90d01461ddb6beb81ac6479f5195286107e19f1f994ac95b43a39d1b788b4548491260c9ddc531ebd0aa15d351c9d7de82c19848b70295a2b99bc860acc2021af2b06441a07b4e41790ae74e875502a

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 11776)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 5888)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2944)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1472)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 736)) &&& 0xffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 368)) &&& 0xffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff
  let x := (x ||| (x <<< 184)) &&& 0xfffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000fffffff
  let x := (x ||| (x <<< 92)) &&& 0xfffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff00000000000000000000000fffc00000000000000000000003fff
  let x := (x ||| (x <<< 46)) &&& 0x1fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f000000000003f800000000001fc00000000000fe000000000007f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 97 53 127 70368744177663 391 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 62 :=
  certifiedLie 97 53 127 70368744177663 391 pick data valid

#print axioms TasakaFour.Packed.N062.iso
end TasakaFour.Packed.N062
