import FourLieCertificate

/-! Kernel-checked witness for weight 58. -/
namespace TasakaFour.Packed.N058
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick (i : ℕ) : Quad 23 :=
  if i < 158 then
    if i < 79 then
      if i < 39 then
        if i < 19 then
          if i < 9 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  ⟨0,1,0,22,rfl⟩
                else
                  ⟨0,1,1,21,rfl⟩
              else
                if i < 3 then
                  ⟨0,1,2,20,rfl⟩
                else
                  ⟨0,1,3,19,rfl⟩
            else
              if i < 6 then
                if i < 5 then
                  ⟨0,1,4,18,rfl⟩
                else
                  ⟨0,1,5,17,rfl⟩
              else
                if i < 7 then
                  ⟨0,1,6,16,rfl⟩
                else
                  if i < 8 then
                    ⟨0,1,7,15,rfl⟩
                  else
                    ⟨0,1,8,14,rfl⟩
          else
            if i < 14 then
              if i < 11 then
                if i < 10 then
                  ⟨0,1,9,13,rfl⟩
                else
                  ⟨0,1,10,12,rfl⟩
              else
                if i < 12 then
                  ⟨0,1,11,11,rfl⟩
                else
                  if i < 13 then
                    ⟨0,1,12,10,rfl⟩
                  else
                    ⟨0,1,13,9,rfl⟩
            else
              if i < 16 then
                if i < 15 then
                  ⟨0,1,14,8,rfl⟩
                else
                  ⟨0,1,15,7,rfl⟩
              else
                if i < 17 then
                  ⟨0,1,16,6,rfl⟩
                else
                  if i < 18 then
                    ⟨0,1,17,5,rfl⟩
                  else
                    ⟨0,1,18,4,rfl⟩
        else
          if i < 29 then
            if i < 24 then
              if i < 21 then
                if i < 20 then
                  ⟨0,1,19,3,rfl⟩
                else
                  ⟨0,2,0,21,rfl⟩
              else
                if i < 22 then
                  ⟨0,2,1,20,rfl⟩
                else
                  if i < 23 then
                    ⟨0,2,2,19,rfl⟩
                  else
                    ⟨0,2,3,18,rfl⟩
            else
              if i < 26 then
                if i < 25 then
                  ⟨0,2,4,17,rfl⟩
                else
                  ⟨0,2,5,16,rfl⟩
              else
                if i < 27 then
                  ⟨0,2,6,15,rfl⟩
                else
                  if i < 28 then
                    ⟨0,2,7,14,rfl⟩
                  else
                    ⟨0,2,8,13,rfl⟩
          else
            if i < 34 then
              if i < 31 then
                if i < 30 then
                  ⟨0,2,9,12,rfl⟩
                else
                  ⟨0,2,10,11,rfl⟩
              else
                if i < 32 then
                  ⟨0,2,11,10,rfl⟩
                else
                  if i < 33 then
                    ⟨0,2,12,9,rfl⟩
                  else
                    ⟨0,2,13,8,rfl⟩
            else
              if i < 36 then
                if i < 35 then
                  ⟨0,2,14,7,rfl⟩
                else
                  ⟨0,2,15,6,rfl⟩
              else
                if i < 37 then
                  ⟨0,2,16,5,rfl⟩
                else
                  if i < 38 then
                    ⟨0,2,17,4,rfl⟩
                  else
                    ⟨0,3,1,19,rfl⟩
      else
        if i < 59 then
          if i < 49 then
            if i < 44 then
              if i < 41 then
                if i < 40 then
                  ⟨0,3,2,18,rfl⟩
                else
                  ⟨0,3,3,17,rfl⟩
              else
                if i < 42 then
                  ⟨0,3,4,16,rfl⟩
                else
                  if i < 43 then
                    ⟨0,3,5,15,rfl⟩
                  else
                    ⟨0,3,6,14,rfl⟩
            else
              if i < 46 then
                if i < 45 then
                  ⟨0,3,7,13,rfl⟩
                else
                  ⟨0,3,8,12,rfl⟩
              else
                if i < 47 then
                  ⟨0,3,9,11,rfl⟩
                else
                  if i < 48 then
                    ⟨0,3,10,10,rfl⟩
                  else
                    ⟨0,3,11,9,rfl⟩
          else
            if i < 54 then
              if i < 51 then
                if i < 50 then
                  ⟨0,3,12,8,rfl⟩
                else
                  ⟨0,3,13,7,rfl⟩
              else
                if i < 52 then
                  ⟨0,3,14,6,rfl⟩
                else
                  if i < 53 then
                    ⟨0,3,15,5,rfl⟩
                  else
                    ⟨0,3,16,4,rfl⟩
            else
              if i < 56 then
                if i < 55 then
                  ⟨0,3,17,3,rfl⟩
                else
                  ⟨0,4,0,19,rfl⟩
              else
                if i < 57 then
                  ⟨0,4,1,18,rfl⟩
                else
                  if i < 58 then
                    ⟨0,4,2,17,rfl⟩
                  else
                    ⟨0,4,3,16,rfl⟩
        else
          if i < 69 then
            if i < 64 then
              if i < 61 then
                if i < 60 then
                  ⟨0,4,4,15,rfl⟩
                else
                  ⟨0,4,5,14,rfl⟩
              else
                if i < 62 then
                  ⟨0,4,6,13,rfl⟩
                else
                  if i < 63 then
                    ⟨0,4,7,12,rfl⟩
                  else
                    ⟨0,4,8,11,rfl⟩
            else
              if i < 66 then
                if i < 65 then
                  ⟨0,4,9,10,rfl⟩
                else
                  ⟨0,4,10,9,rfl⟩
              else
                if i < 67 then
                  ⟨0,4,11,8,rfl⟩
                else
                  if i < 68 then
                    ⟨0,4,12,7,rfl⟩
                  else
                    ⟨0,4,13,6,rfl⟩
          else
            if i < 74 then
              if i < 71 then
                if i < 70 then
                  ⟨0,4,14,5,rfl⟩
                else
                  ⟨0,4,15,4,rfl⟩
              else
                if i < 72 then
                  ⟨0,4,16,3,rfl⟩
                else
                  if i < 73 then
                    ⟨0,5,1,17,rfl⟩
                  else
                    ⟨0,5,2,16,rfl⟩
            else
              if i < 76 then
                if i < 75 then
                  ⟨0,5,3,15,rfl⟩
                else
                  ⟨0,5,4,14,rfl⟩
              else
                if i < 77 then
                  ⟨0,5,5,13,rfl⟩
                else
                  if i < 78 then
                    ⟨0,5,6,12,rfl⟩
                  else
                    ⟨0,5,7,11,rfl⟩
    else
      if i < 118 then
        if i < 98 then
          if i < 88 then
            if i < 83 then
              if i < 81 then
                if i < 80 then
                  ⟨0,5,8,10,rfl⟩
                else
                  ⟨0,5,9,9,rfl⟩
              else
                if i < 82 then
                  ⟨0,5,10,8,rfl⟩
                else
                  ⟨0,5,11,7,rfl⟩
            else
              if i < 85 then
                if i < 84 then
                  ⟨0,5,12,6,rfl⟩
                else
                  ⟨0,5,13,5,rfl⟩
              else
                if i < 86 then
                  ⟨0,5,14,4,rfl⟩
                else
                  if i < 87 then
                    ⟨0,5,15,3,rfl⟩
                  else
                    ⟨0,6,1,16,rfl⟩
          else
            if i < 93 then
              if i < 90 then
                if i < 89 then
                  ⟨0,6,2,15,rfl⟩
                else
                  ⟨0,6,3,14,rfl⟩
              else
                if i < 91 then
                  ⟨0,6,4,13,rfl⟩
                else
                  if i < 92 then
                    ⟨0,6,5,12,rfl⟩
                  else
                    ⟨0,6,6,11,rfl⟩
            else
              if i < 95 then
                if i < 94 then
                  ⟨0,6,7,10,rfl⟩
                else
                  ⟨0,6,8,9,rfl⟩
              else
                if i < 96 then
                  ⟨0,6,9,8,rfl⟩
                else
                  if i < 97 then
                    ⟨0,6,10,7,rfl⟩
                  else
                    ⟨0,6,11,6,rfl⟩
        else
          if i < 108 then
            if i < 103 then
              if i < 100 then
                if i < 99 then
                  ⟨0,6,12,5,rfl⟩
                else
                  ⟨0,6,13,4,rfl⟩
              else
                if i < 101 then
                  ⟨0,6,14,3,rfl⟩
                else
                  if i < 102 then
                    ⟨0,7,1,15,rfl⟩
                  else
                    ⟨0,7,2,14,rfl⟩
            else
              if i < 105 then
                if i < 104 then
                  ⟨0,7,3,13,rfl⟩
                else
                  ⟨0,7,4,12,rfl⟩
              else
                if i < 106 then
                  ⟨0,7,5,11,rfl⟩
                else
                  if i < 107 then
                    ⟨0,7,6,10,rfl⟩
                  else
                    ⟨0,7,7,9,rfl⟩
          else
            if i < 113 then
              if i < 110 then
                if i < 109 then
                  ⟨0,7,8,8,rfl⟩
                else
                  ⟨0,7,9,7,rfl⟩
              else
                if i < 111 then
                  ⟨0,7,10,6,rfl⟩
                else
                  if i < 112 then
                    ⟨0,7,11,5,rfl⟩
                  else
                    ⟨0,7,12,4,rfl⟩
            else
              if i < 115 then
                if i < 114 then
                  ⟨0,7,13,3,rfl⟩
                else
                  ⟨0,7,14,2,rfl⟩
              else
                if i < 116 then
                  ⟨0,8,2,13,rfl⟩
                else
                  if i < 117 then
                    ⟨0,8,3,12,rfl⟩
                  else
                    ⟨0,8,4,11,rfl⟩
      else
        if i < 138 then
          if i < 128 then
            if i < 123 then
              if i < 120 then
                if i < 119 then
                  ⟨0,8,5,10,rfl⟩
                else
                  ⟨0,8,6,9,rfl⟩
              else
                if i < 121 then
                  ⟨0,8,7,8,rfl⟩
                else
                  if i < 122 then
                    ⟨0,8,8,7,rfl⟩
                  else
                    ⟨0,8,9,6,rfl⟩
            else
              if i < 125 then
                if i < 124 then
                  ⟨0,8,10,5,rfl⟩
                else
                  ⟨0,8,11,4,rfl⟩
              else
                if i < 126 then
                  ⟨0,8,12,3,rfl⟩
                else
                  if i < 127 then
                    ⟨0,9,1,13,rfl⟩
                  else
                    ⟨0,9,2,12,rfl⟩
          else
            if i < 133 then
              if i < 130 then
                if i < 129 then
                  ⟨0,9,3,11,rfl⟩
                else
                  ⟨0,9,4,10,rfl⟩
              else
                if i < 131 then
                  ⟨0,9,5,9,rfl⟩
                else
                  if i < 132 then
                    ⟨0,9,6,8,rfl⟩
                  else
                    ⟨0,9,7,7,rfl⟩
            else
              if i < 135 then
                if i < 134 then
                  ⟨0,9,8,6,rfl⟩
                else
                  ⟨0,9,9,5,rfl⟩
              else
                if i < 136 then
                  ⟨0,9,10,4,rfl⟩
                else
                  if i < 137 then
                    ⟨0,9,11,3,rfl⟩
                  else
                    ⟨0,9,12,2,rfl⟩
        else
          if i < 148 then
            if i < 143 then
              if i < 140 then
                if i < 139 then
                  ⟨0,10,2,11,rfl⟩
                else
                  ⟨0,10,3,10,rfl⟩
              else
                if i < 141 then
                  ⟨0,10,4,9,rfl⟩
                else
                  if i < 142 then
                    ⟨0,10,5,8,rfl⟩
                  else
                    ⟨0,10,6,7,rfl⟩
            else
              if i < 145 then
                if i < 144 then
                  ⟨0,10,7,6,rfl⟩
                else
                  ⟨0,10,8,5,rfl⟩
              else
                if i < 146 then
                  ⟨0,10,9,4,rfl⟩
                else
                  if i < 147 then
                    ⟨0,10,10,3,rfl⟩
                  else
                    ⟨0,10,11,2,rfl⟩
          else
            if i < 153 then
              if i < 150 then
                if i < 149 then
                  ⟨0,11,2,10,rfl⟩
                else
                  ⟨0,11,3,9,rfl⟩
              else
                if i < 151 then
                  ⟨0,11,4,8,rfl⟩
                else
                  if i < 152 then
                    ⟨0,11,5,7,rfl⟩
                  else
                    ⟨0,11,6,6,rfl⟩
            else
              if i < 155 then
                if i < 154 then
                  ⟨0,11,7,5,rfl⟩
                else
                  ⟨0,11,8,4,rfl⟩
              else
                if i < 156 then
                  ⟨0,11,9,3,rfl⟩
                else
                  if i < 157 then
                    ⟨0,11,10,2,rfl⟩
                  else
                    ⟨0,12,2,9,rfl⟩
  else
    if i < 237 then
      if i < 197 then
        if i < 177 then
          if i < 167 then
            if i < 162 then
              if i < 160 then
                if i < 159 then
                  ⟨0,12,3,8,rfl⟩
                else
                  ⟨0,12,4,7,rfl⟩
              else
                if i < 161 then
                  ⟨0,12,5,6,rfl⟩
                else
                  ⟨0,12,6,5,rfl⟩
            else
              if i < 164 then
                if i < 163 then
                  ⟨0,12,7,4,rfl⟩
                else
                  ⟨0,12,8,3,rfl⟩
              else
                if i < 165 then
                  ⟨0,13,3,7,rfl⟩
                else
                  if i < 166 then
                    ⟨0,13,4,6,rfl⟩
                  else
                    ⟨0,13,5,5,rfl⟩
          else
            if i < 172 then
              if i < 169 then
                if i < 168 then
                  ⟨0,13,6,4,rfl⟩
                else
                  ⟨0,13,7,3,rfl⟩
              else
                if i < 170 then
                  ⟨0,13,8,2,rfl⟩
                else
                  if i < 171 then
                    ⟨0,14,2,7,rfl⟩
                  else
                    ⟨0,14,3,6,rfl⟩
            else
              if i < 174 then
                if i < 173 then
                  ⟨0,14,4,5,rfl⟩
                else
                  ⟨0,14,5,4,rfl⟩
              else
                if i < 175 then
                  ⟨0,14,6,3,rfl⟩
                else
                  if i < 176 then
                    ⟨0,15,3,5,rfl⟩
                  else
                    ⟨0,15,4,4,rfl⟩
        else
          if i < 187 then
            if i < 182 then
              if i < 179 then
                if i < 178 then
                  ⟨0,15,5,3,rfl⟩
                else
                  ⟨0,15,6,2,rfl⟩
              else
                if i < 180 then
                  ⟨0,16,3,4,rfl⟩
                else
                  if i < 181 then
                    ⟨0,16,4,3,rfl⟩
                  else
                    ⟨1,3,1,18,rfl⟩
            else
              if i < 184 then
                if i < 183 then
                  ⟨1,3,2,17,rfl⟩
                else
                  ⟨1,3,3,16,rfl⟩
              else
                if i < 185 then
                  ⟨1,3,4,15,rfl⟩
                else
                  if i < 186 then
                    ⟨1,3,5,14,rfl⟩
                  else
                    ⟨1,3,6,13,rfl⟩
          else
            if i < 192 then
              if i < 189 then
                if i < 188 then
                  ⟨1,3,7,12,rfl⟩
                else
                  ⟨1,3,8,11,rfl⟩
              else
                if i < 190 then
                  ⟨1,3,9,10,rfl⟩
                else
                  if i < 191 then
                    ⟨1,3,10,9,rfl⟩
                  else
                    ⟨1,3,11,8,rfl⟩
            else
              if i < 194 then
                if i < 193 then
                  ⟨1,3,12,7,rfl⟩
                else
                  ⟨1,3,13,6,rfl⟩
              else
                if i < 195 then
                  ⟨1,3,14,5,rfl⟩
                else
                  if i < 196 then
                    ⟨1,3,15,4,rfl⟩
                  else
                    ⟨1,4,2,16,rfl⟩
      else
        if i < 217 then
          if i < 207 then
            if i < 202 then
              if i < 199 then
                if i < 198 then
                  ⟨1,4,3,15,rfl⟩
                else
                  ⟨1,4,4,14,rfl⟩
              else
                if i < 200 then
                  ⟨1,4,5,13,rfl⟩
                else
                  if i < 201 then
                    ⟨1,4,6,12,rfl⟩
                  else
                    ⟨1,4,7,11,rfl⟩
            else
              if i < 204 then
                if i < 203 then
                  ⟨1,4,8,10,rfl⟩
                else
                  ⟨1,4,9,9,rfl⟩
              else
                if i < 205 then
                  ⟨1,4,10,8,rfl⟩
                else
                  if i < 206 then
                    ⟨1,4,11,7,rfl⟩
                  else
                    ⟨1,4,12,6,rfl⟩
          else
            if i < 212 then
              if i < 209 then
                if i < 208 then
                  ⟨1,4,13,5,rfl⟩
                else
                  ⟨1,4,14,4,rfl⟩
              else
                if i < 210 then
                  ⟨1,5,2,15,rfl⟩
                else
                  if i < 211 then
                    ⟨1,5,3,14,rfl⟩
                  else
                    ⟨1,5,4,13,rfl⟩
            else
              if i < 214 then
                if i < 213 then
                  ⟨1,5,5,12,rfl⟩
                else
                  ⟨1,5,6,11,rfl⟩
              else
                if i < 215 then
                  ⟨1,5,7,10,rfl⟩
                else
                  if i < 216 then
                    ⟨1,5,8,9,rfl⟩
                  else
                    ⟨1,5,9,8,rfl⟩
        else
          if i < 227 then
            if i < 222 then
              if i < 219 then
                if i < 218 then
                  ⟨1,5,10,7,rfl⟩
                else
                  ⟨1,5,11,6,rfl⟩
              else
                if i < 220 then
                  ⟨1,5,12,5,rfl⟩
                else
                  if i < 221 then
                    ⟨1,5,13,4,rfl⟩
                  else
                    ⟨1,6,2,14,rfl⟩
            else
              if i < 224 then
                if i < 223 then
                  ⟨1,6,3,13,rfl⟩
                else
                  ⟨1,6,4,12,rfl⟩
              else
                if i < 225 then
                  ⟨1,6,5,11,rfl⟩
                else
                  if i < 226 then
                    ⟨1,6,6,10,rfl⟩
                  else
                    ⟨1,6,7,9,rfl⟩
          else
            if i < 232 then
              if i < 229 then
                if i < 228 then
                  ⟨1,6,8,8,rfl⟩
                else
                  ⟨1,6,9,7,rfl⟩
              else
                if i < 230 then
                  ⟨1,6,10,6,rfl⟩
                else
                  if i < 231 then
                    ⟨1,6,11,5,rfl⟩
                  else
                    ⟨1,6,12,4,rfl⟩
            else
              if i < 234 then
                if i < 233 then
                  ⟨1,6,13,3,rfl⟩
                else
                  ⟨1,7,3,12,rfl⟩
              else
                if i < 235 then
                  ⟨1,7,4,11,rfl⟩
                else
                  if i < 236 then
                    ⟨1,7,5,10,rfl⟩
                  else
                    ⟨1,7,6,9,rfl⟩
    else
      if i < 276 then
        if i < 256 then
          if i < 246 then
            if i < 241 then
              if i < 239 then
                if i < 238 then
                  ⟨1,7,7,8,rfl⟩
                else
                  ⟨1,7,8,7,rfl⟩
              else
                if i < 240 then
                  ⟨1,7,9,6,rfl⟩
                else
                  ⟨1,7,10,5,rfl⟩
            else
              if i < 243 then
                if i < 242 then
                  ⟨1,7,11,4,rfl⟩
                else
                  ⟨1,8,2,12,rfl⟩
              else
                if i < 244 then
                  ⟨1,8,3,11,rfl⟩
                else
                  if i < 245 then
                    ⟨1,8,4,10,rfl⟩
                  else
                    ⟨1,8,5,9,rfl⟩
          else
            if i < 251 then
              if i < 248 then
                if i < 247 then
                  ⟨1,8,6,8,rfl⟩
                else
                  ⟨1,8,7,7,rfl⟩
              else
                if i < 249 then
                  ⟨1,8,8,6,rfl⟩
                else
                  if i < 250 then
                    ⟨1,8,9,5,rfl⟩
                  else
                    ⟨1,8,10,4,rfl⟩
            else
              if i < 253 then
                if i < 252 then
                  ⟨1,8,11,3,rfl⟩
                else
                  ⟨1,9,3,10,rfl⟩
              else
                if i < 254 then
                  ⟨1,9,4,9,rfl⟩
                else
                  if i < 255 then
                    ⟨1,9,5,8,rfl⟩
                  else
                    ⟨1,9,6,7,rfl⟩
        else
          if i < 266 then
            if i < 261 then
              if i < 258 then
                if i < 257 then
                  ⟨1,9,7,6,rfl⟩
                else
                  ⟨1,9,8,5,rfl⟩
              else
                if i < 259 then
                  ⟨1,9,9,4,rfl⟩
                else
                  if i < 260 then
                    ⟨1,9,10,3,rfl⟩
                  else
                    ⟨1,10,3,9,rfl⟩
            else
              if i < 263 then
                if i < 262 then
                  ⟨1,10,4,8,rfl⟩
                else
                  ⟨1,10,5,7,rfl⟩
              else
                if i < 264 then
                  ⟨1,10,6,6,rfl⟩
                else
                  if i < 265 then
                    ⟨1,10,7,5,rfl⟩
                  else
                    ⟨1,10,8,4,rfl⟩
          else
            if i < 271 then
              if i < 268 then
                if i < 267 then
                  ⟨1,10,9,3,rfl⟩
                else
                  ⟨1,11,3,8,rfl⟩
              else
                if i < 269 then
                  ⟨1,11,4,7,rfl⟩
                else
                  if i < 270 then
                    ⟨1,11,5,6,rfl⟩
                  else
                    ⟨1,11,6,5,rfl⟩
            else
              if i < 273 then
                if i < 272 then
                  ⟨1,11,7,4,rfl⟩
                else
                  ⟨1,12,4,6,rfl⟩
              else
                if i < 274 then
                  ⟨1,12,5,5,rfl⟩
                else
                  if i < 275 then
                    ⟨1,12,6,4,rfl⟩
                  else
                    ⟨1,12,7,3,rfl⟩
      else
        if i < 296 then
          if i < 286 then
            if i < 281 then
              if i < 278 then
                if i < 277 then
                  ⟨1,13,3,6,rfl⟩
                else
                  ⟨1,13,4,5,rfl⟩
              else
                if i < 279 then
                  ⟨2,5,3,13,rfl⟩
                else
                  if i < 280 then
                    ⟨2,5,4,12,rfl⟩
                  else
                    ⟨2,5,5,11,rfl⟩
            else
              if i < 283 then
                if i < 282 then
                  ⟨2,5,6,10,rfl⟩
                else
                  ⟨2,5,7,9,rfl⟩
              else
                if i < 284 then
                  ⟨2,5,8,8,rfl⟩
                else
                  if i < 285 then
                    ⟨2,5,9,7,rfl⟩
                  else
                    ⟨2,5,10,6,rfl⟩
          else
            if i < 291 then
              if i < 288 then
                if i < 287 then
                  ⟨2,5,11,5,rfl⟩
                else
                  ⟨2,5,12,4,rfl⟩
              else
                if i < 289 then
                  ⟨2,6,4,11,rfl⟩
                else
                  if i < 290 then
                    ⟨2,6,5,10,rfl⟩
                  else
                    ⟨2,6,6,9,rfl⟩
            else
              if i < 293 then
                if i < 292 then
                  ⟨2,6,7,8,rfl⟩
                else
                  ⟨2,6,8,7,rfl⟩
              else
                if i < 294 then
                  ⟨2,6,9,6,rfl⟩
                else
                  if i < 295 then
                    ⟨2,6,10,5,rfl⟩
                  else
                    ⟨2,7,4,10,rfl⟩
        else
          if i < 306 then
            if i < 301 then
              if i < 298 then
                if i < 297 then
                  ⟨2,7,5,9,rfl⟩
                else
                  ⟨2,7,6,8,rfl⟩
              else
                if i < 299 then
                  ⟨2,7,7,7,rfl⟩
                else
                  if i < 300 then
                    ⟨2,7,8,6,rfl⟩
                  else
                    ⟨2,7,9,5,rfl⟩
            else
              if i < 303 then
                if i < 302 then
                  ⟨2,7,10,4,rfl⟩
                else
                  ⟨2,8,4,9,rfl⟩
              else
                if i < 304 then
                  ⟨2,8,5,8,rfl⟩
                else
                  if i < 305 then
                    ⟨2,8,6,7,rfl⟩
                  else
                    ⟨2,8,7,6,rfl⟩
          else
            if i < 311 then
              if i < 308 then
                if i < 307 then
                  ⟨2,8,8,5,rfl⟩
                else
                  ⟨2,8,9,4,rfl⟩
              else
                if i < 309 then
                  ⟨2,9,4,8,rfl⟩
                else
                  if i < 310 then
                    ⟨2,9,5,7,rfl⟩
                  else
                    ⟨2,9,6,6,rfl⟩
            else
              if i < 313 then
                if i < 312 then
                  ⟨2,9,7,5,rfl⟩
                else
                  ⟨2,9,8,4,rfl⟩
              else
                if i < 314 then
                  ⟨2,10,4,7,rfl⟩
                else
                  if i < 315 then
                    ⟨2,10,5,6,rfl⟩
                  else
                    ⟨2,10,6,5,rfl⟩

def dense (a b c : ℕ) : ℕ :=
  if a < 17 then
    if a < 14 then
      if a < 12 then
        0x0
      else
        if a < 13 then
          if b < 7 then
            if b < 4 then
              if b < 1 then
                if c < 11 then
                  0x0
                else
                  0x35958100e65608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x0
            else
              if b < 5 then
                if c < 7 then
                  0x0
                else
                  0x5019378ed3810325b13cda36a3b4638a579d94e28aaa09cf9e7995902aa7c73a654d95e383a2254f34bc56c8df5f58129f7ae7c0488b2a2f0a4644367e1c8966f16e90780c286d7675a9631df53295a4b6118a32f37e6e0489f78983b01a3b6752215941a2e1acf8cbdf41447afdc96c081d595f0c40d32dd11cb62d21ddb4eaf19da720a88d23abb143c3692c824e8bc3b7ddcc3f2b92cb38a135a8b55ea6094d6a9db34d8526956c00504166996311960cf5ae11932096541fc4b0da2a3d1ee4a436de8b04b458a9f29a0b92edd7939b335d8153c33668ee684b4f107cd452ccab704c972260df244f93519d
              else
                if b < 6 then
                  if c < 3 then
                    if c < 1 then
                      0xcb89237b43cb6446286f02ad99197298b6e4734ce04a33b82a9ddeca486131a16f047779a056029776dea9fe16542683346700d4c5ac3df46201c177622a98359671302342006c1f9e61cbc51c9c9954b32db3d5393e953c5565135f0ba186723b20690524ec6d74615d23e7403095ee196a262b17775a8c5ea5e520fa7549fd0fe39cec4465c1bb3782adc6d5b26bc806150b5d0a9c3555f3cc0e6a8e0ac1b1dd5578d0f4014569cce64c3eaebc3c6253a585f0c535641129ac8a030cbe71a5c7cc0d3dddce83101ebc3dfba7719d7b3c17e30e536b46dcb4212d3ec1365db2cb74b8205464ae6f0a873355c3
                    else
                      if c < 2 then
                        0x4f1202971d692e6e1df1908100f9aa136c0acb61237d26f306a2d35cb1a49021684d20c9f0361dbb87395d19bba8e29f5a0a74b43f352abefb2b7c1810accb125c83c0c44e318b1ba15a63c24876120caace6de06ae07c503f34ed03d15869da129db5c92a2fe9d760b1d654b0948960a123c0aa1c9fb4c86f71c5ead86e3531ec236ae3bd7ed667ae2b6d5771e774a60388074ea78d7016e682f0bc3f60a7a6418ba2016053601274ad19d45e2e89b43c0b4cab1699f05c3e509eb67bbbade2acc9957c5e4f4c5301bfb14d59085af1139fe3774ed8c5e3ac7c9bde0e0e91e8f644dd530d5f0a0c2085f247f4
                      else
                        0x90fcce7ee1cdc202b7655ca0939c40258ee47db88ca0d251b62eb75715835a98c1dd978f5fac2b36025e0d2c5857b354544ae0d510d95d20b977ce1b29b7f4dca97c9cf9f53767835e3a0ee194983b4c4f97098bf111b42da9481b21f79991b8711c3ab008f7480ae5b1bc887147ab522ed10971d21b6ac015266967ac2b8394924f4923ab3c586e30c00afd7cb3c3e5155a26cade2629f7681ae9a320f8eeded9b75c308b609e9a52374cd8291dd4e652587607db5c02c509168a8bbb74c165b63f26d88274d94a3c9555ae29a083ded4db4578d26f589ce11bedec06f4a0a784c3585bb192aca52f20415676
                  else
                    if c < 5 then
                      if c < 4 then
                        0xaad30c9a324d9c20216a42fae7249dde0f056d16e701ac0f8521a6332120b419813ad62de44056a69227c0daf12eb8d1ea4f1ee5b1b07936f43de1d8eab1002c1c19267164a376ddec16136673ba447ef78b50daa4705e986338145c4d716e519cc0596539919de1fa874caae28d377b932ab87cb4495d1343a62173c2f293b2d0bfb789ea25672f45eb6e13b6457600a2ad869ad4aad9434fae78677faae83fa9d610cdb72d4058019ecc7240a9993edc3082d1582160e6a2ca86e553c769f41acaaacdd3c624328d9621d0e943d2a70ce04e409f69e3ed4f4bf2e551698e04820d4301d4743b79ae651f0d6d
                      else
                        0x49a1a9dacaee7f439b8eb812ae8b449831c69528dfba83cba6cc6e1d7b5a3137500c664aee0633ed9d9884258079866d3447293a096dc3ba904ae51a4e97101b0a246cd4930c836d08486dc53c8cb50aaca05347c6c06dd433c251c774e84b6e895da7b292b15729c1148d123b74f2bde349cfa0a4ae995b5c6b9456f7eeef4ba7e3748d15312a0cabea1cb01b4e0b00bd1b506a970529c4cea4ed65d55bfc6af68e49a64c24be11dc8b07daeb867b40ee5ce223df23660f85e5a2e4f20f0344e3a8f6f329ef7ea0ba551bc1303784493c159a4f27b7609016814d079f26831b3609460c5e1543c0e8a18782eb
                    else
                      if c < 6 then
                        0x3f6964b478547221ebd17578c33022d344251ca5886b61b9e0c381e951e3d848c80a5007de0c52f19d02b07d293585e1bef57a48b3438ac722576e4008af25bad391145719c2d4cd323b90e44b381363577ceb4e9a8180314090c14c07a806633e9d958f72c82baef0d140d1303aba3ec17c98b774ba1e80f17edd8482e31f06e490509a2b606923ad04df5c48097b0ed1e86d9d4158bcf947735898577065be170a352945d392e12fa9791830fba0f1257626921c0a0c8ce589f317296debf455b9e249f98ca1d268974de25c7019d31ab77baf0ec59d9771c86e71a630a542cfe120f625e2c8ab53ea1c81c7
                      else
                        0xf0e46e37ae95794045230a6d7d7540c9bbfa2f8a12333c5dcc1278c4c0506b3292006105074636dcb06422e61029536743673404c026140c4041eaefc6066d5761f616fca2e78bc4d7c83b85644ba710b5be81c1b71a8915124e2e5ed50814ed2d32f6cd2a68e4a9aaeb26b6173b02369a7b4c3a0230d157df8ee9e29d195accea906c5e140d5657b4d6ad21d719c2bbafb5d4d8355a3b90197e2a6c021c4d745bf45776a112096f8c2d20c014a2a6938d6e898508c304931ec60160181c7931d8bba7e606d04e03bc26135471521386c30171146c360b56a5739a96a3df4bc41f70ddab34eb14c2436d5f898c
                else
                  if c < 3 then
                    if c < 1 then
                      0xb04739d4569dc7bd4fca672a07be43dcba2c999c6adaa1d289275bd23adfa37242564550ec3c75d274e10e5abcc0ca96a6e91629bcc343331922e30e366985c5c4a830d21094b49a51644b85416c5d327272047aefcc3744421aaecf3a9579fbd53b3758745192f4eb7a906535672f81f9eaa391f2c8dbdc06c66a0d2eaf5ba40681103ae084133918044158f75669b9a67c256c2c74b224961416f25ba6c89ca131f0980e5d7581ea7d6a3a791ceb34de35095a7cc6fc7e2e784d83a1b6c893dc69e73def0b11cb27b769c2640a3b47a4a56a930b546b91c5ddb81ba87902f6228fcc74dac8df0020fc6ade2d
                    else
                      if c < 2 then
                        0x540417250d2ecb1998797ada039014d46cd07a7e172c43093769a422a3e08567e50126f5a54a06506081ad31af8cedd29f971cf3602b667d2a7a770696b2a32174f42b516ab2305725cc9d816951467e971fc8642fc496a55a69907ad6037efa2084f6a4708a5988b2bc122d1751b75f1bf59e0afc162051ddc09bbb6aec5de71a04a4bb57a46c038db9563836a91bd434dbcf40275d002bc54ca7407a383906a0e39c89a9cf6de388d9dc87132f6b6e9a480682cc303523c0f7c27b4c8b25f1324b97118d8cab88b49953d6757887703a963d37ab6295b3d7cdfa6fb908a1c1146bc0d7a69748dbc170977794
                      else
                        0xc50d27a61622e62391948835b571fa6e8195999a1ec2dbd9d8b82a58eca341bb686c0df593a7c8b50aae2961573b6b3cd3ce4228bcc18164666dbbeeef57dde7186e1a91312b9af498e714acb2d26801a0ccda555e6c518ca1d154e179bdc32085ec90c78e675dc78c5bb1b8229bf0cf60b40457c238aa4633666bb6f7f8d37b46a2b59c98ad043432c34593c67671e55f38626fadbb0d24c0ea2c7a345355dcfc57081e396462950b91ced1591688a8528bacc9290b926fb04fc2f5d1d7c03a9021d6114bd4d82904d6fa69705685a77e4a7a88d4db97e7d08d53308a2e7ad5af3c15e1369768b0ff16baaa2e
                  else
                    if c < 4 then
                      0xeed098c599b089bc075978140a2da401ebb023379164ab841e7bc2e1b1a97b861e48800f2c6df8906db4133867d66811a1c1610e8bf4267560377a32676c15177e36429ba4d41d461a332a7b1132a67908532b1edc02ba67a11562eef00423f8ca74115c0205c81ae1e0444e5c6c5af09b2ca9ade796ae20492db13bb12853004384768c954090ca08b002d75eeed43380a35bac6d39ac9dd829b35e1b4d19da45b8ccdcae82078d859640b6379f16280056711539cb551f7670bcea94082b0d4a009aae4de791e4b1d164904780d8c0643593507892ace1026204887b9c08759073cd5484f28cdbaee11b520f
                    else
                      if c < 5 then
                        0xaa4426c6be92ba9d64d5231a28a6a910c8abc542ca00d41d36f4a1ee0bac6ba5e46cc2537d29e26a5df97331f326b4b15eb51ea891103c5da4ed97328e4f08b6345f70b889e7a8d56ea6eb837cf9503ab920056fbdca9f6446ddc4f39abe3413d118d9a30bc7c2cc319ed67bea4209d2e5e149122611c76757026d3f0d32ce9edbcf95e0a0f966377ca22d9e95b41b7a4e9b48c585ecc1e66d8e54f5daf6a2b903e0901235dc95073ec6f10f93200621e000f08c8991289869ca8923b439a97a2133b4b181027027b924bdd0ebab0a7389db1cce4d02c865cc030d98a93455cd91b51576e1427442890edaf4ee
                      else
                        0xced4421e833c370e13ecb36a4a288a1ad10272475f4919c2d9771e55e3865b66e921069c5f0b0a20f39004fae9b582ba84f66b7d549ae65531b7889dd5357c01ebb800b30d6e71dae24d504598ed2d81776d986e8849af2c1ea1001ea8bd9b6930aefc6f9190654031ef151105a4ccb113694f512bdd961094ed6803ca331f6ac15fc436091c2369d7106707fa2f18c4bca73bcf4869264c0b81fc213d9c96984789a4ad33e4c84e5a901e8459b35679743dbd694d3b8750d4899c3b571ee38c85ac43ed13c8ca7a467851961f1eaa179ac0049a1771fe13a11a63b5bdaf72de9bdccbe17e76e96a8370a826ce
          else
            if b < 9 then
              if b < 8 then
                if c < 2 then
                  if c < 1 then
                    0x8800debd40eac9ce332ec433775cac55619f7364b61ef45bbb60787dee0329bdd06641e16df7f83c202844c396dcfc90b00cd708a5105bac498922f05c73a70dece2a49ea9dc03b937403cafae78aca5aa99d352d70034cd175b46db6c305b70d4db578741e05f2e872fb2f2ab306221e45ae9a44f3f562b519b7921063b1ac87b2535b8a72634edf48cc37a560633b648b5075b5e444aa2d84a6e45014860be4d00251507be5637cb61b52403b2936b33434e02e81ef9dd481eb88565ecd3ba60fe1026b40c6f7d1b197044b48e99d94100aa98dfb030c305e5a5724a28e97b15c891cbc0bbb348fca52a0721
                  else
                    0xc231949a29f459c5fae815981cc852b5d8077b9a6427a5eb688e6b17baeb6866cfea2087c760a1c69a30871bcd26e12694330c0398d49d419bb476818caf2338b80bb802446e38e00fb2b5de443044255835dadb2cd38e6f8b477b38825580a2a361cf3d6152aaab00b7c8cc4f79b3dc7d5e68c21764fd7b13b491bf7ce7163b951ea436f1d318a1f03013bab9cc08203156c64c80d0addcc39318528985452c0ec45eb1c306fa16464f0ac46ac70a840659361a35c5d466aa096e08922f06309ef6ae2401b135e172776eb50b33a7a661565aab62a5622d5966f7d96b8525c5d0028383400c780129d2917c9c
                else
                  if c < 3 then
                    0x211af034e8acac1c6e6fa6513e513c96244de8d42e7656c1d884720e9be68ee55ebe04e32a301979b4ee7b3452e2f224163e5d4b1a806ada736bb2b34b5ccd6574ec9b94dac26d19bf2ddb1c23fadad414a1d980e0e18c21863b7f0d96ab95c3c98288c2f102693cc88793ad7b3e4b22845ba29669b85427031354e726cd609c04b6eb80dd5146dc7e7226672229be783476b452a400e143364c88d86585230a46df7e73412d7d607c5f1b72938e6ea6f1c4b3516eb4cea414a5c8b3d1365e3789ed7b70f17550cb2f2255dc6a502f260a32a56eadb9d30f49a9e5a1ec5716183248c2f729a1db26bd0ecaff17
                  else
                    if c < 4 then
                      0xeb3bc2b267fc3d49f931b455888d1240715062122c431c5d1a82664d4c737d9dfc54932c291bf5ec9e0c26f8d710fd445d41ac6427eb0e18a08cab80e226f0894684676f16e8635288f51605ea7abe7608951dfb947d62e6382e01935066e2ed59d5f880a170a525f97a9bf8bcb076994df0afbc1a789b2f688292b6be65a38f30eb33d87a5e396b2a55ddf79baf8612dd14d7b6aee37a9e8a41c156a180686037a75106abd601e9561e551d44242a27ccae240e6a2965c881567d695b5ce6d8eaa0f183739acfbb786f1b9f4589b54c2c1f30c15c7174709f912009bcb0a0b60a2a308daa484b71524308e30a
                    else
                      0x933eca87938c429d9e365559bad7f8a6e9fbb0260d7ec2f779d0837852078f1de82350a49e1c2d18984b12d36a406c80a349ddb67c854ca74d06f44fce72f6d66d2165734791b9ba66f4ee81c4d1146e5e3a319a1dd1e525119957256c8f65b4922b17bed88fb82327e6635e0489c7077dcab24e01564a18d317233cda9b7402c259a65f244dda3b8a523d3d8808cb3407a50b94f9206a610a9545abc4a8d4b95edbd202de4b940ff30dcd643033b631a6979553eac2dc024014e854ef5b8d5bbcbe05b3260e8f07fc590ea36613447ac0e1848dc33867d42ac8e7293d783a8e3b4c62ee386ecd2803ed928f2a
              else
                if c < 2 then
                  if c < 1 then
                    0x3ce028262ae087a437715d8b4de9c949f2eb29805056a36e96e1032327af6148200df70de92b2332ed216c75ef809e4f5d950dc30c291040d7838d4076c7863436e60addc585034d09afb12df16f73108983642060b43a44e9c7625a81c708eaa809e79cc756eb186ee2f3754ed20da4ea2c2895a81d589eade7550f01072be924725340d4f819532ecc166dbc734b0c3d024eb0b1bd14bb35e92114fee8a58c8bcd9cdfafa730e5c374e2276b1c76ead97ccc1a3d61e44672902f26b2649b3a1c850a2eacf341616ea4ac059ebb4a0df08b273b8753ef4550236395f5698ab57c296c85075222d538671bb4
                  else
                    0x7ed7cd6970cb59da89677ca3a555f7b80e311deafbb05c72be9d139bbd0629e89d1b784f05896a146bcce34d4a19f29c96ac8298a3bc5a6a6693acc6052c62188c37ac84f97b59e6e46622ac05493ae1a7ca722421b0e1aa94d079c251658699e614bb8584c3c0d230e36a83da3cb5748af6823221a67107ade8aabf78d67961e829accc213e511b9ea86ae2c0e08448c2ab6f162c578e3e67b7402f4b654fa0ee9aadf3104e32d9c4108dad16cfb89e2b3d12b6390e821ad157a5383458c52a36d375a624e061e1877429ab3626a49f4ba4eac2f4c54f0544d12de68e8e5f076d55b7ed7330053c127404a9b1
                else
                  if c < 3 then
                    0x77925096610aab6e1df1b84bf041db53a8d97c0788a9c8ec6858ec944e0cad846e6e2d141cf3247bacdc12c73cd06327cd6f43e1d51823d1641a5d23695eaa659c1adc310c58aebca742e3f5ec928c2b7713b523259e1bb350d6c6baa96da373729a7823ad8566f0e6923537a89a976b1d0bba58f2391dd99908794020314d394df720969d790105c2320ed6a05860daa2c22799780a00cae004c314cd0d4d865a7e8c2770e9a1541a5858d116d6169cade91d674450248f7d98c2ca9bfa91296846d485bc7ea65a3059ae716d844eb8c67caa9287dc7632c2546973333304782f02661b498ec35554b7cf3db
                  else
                    0x9abd014f8d14acaf20615c73718293d31f1cb9f44d26823494e858b9286230ae39461da15354f1bf3de3b2c5864d40e523816ad254cdd370282384ca4614a437c4e9bf3da7860897285e32623e5a7ba727e17f0b7ea3108390e9c091742c8b9a9e9f2bb002ed34a31ea34a97a25b6fa07678c6301c2086f85a5d0e8e552114cd9cae53f594989795abdc1f596d30f94fc1b22b343d8c348d8c15ec08c93e886391397c3d9fb3a400b2421636876620605a89838c7c3188c88c6630ef2644894b3ccb705a75f27c974bc4c05c1632b37110a1027d2b23c99108f6ea7748745aa9261c994d3cc83086931914dbc3
            else
              if b < 10 then
                if c < 1 then
                  0x89900f87bca7e3411c9c52d465ec5b42d7e5c8fba4e03733b2d8c97bc0711797e5b3457b46a6586991fa05ad046d639e3ae77a750b3204c8f304ac3778d15ab9eaea4eb4ceb33eea88d5324b404275f135df35845dc7fabbb7ab2b413838f2c90e8f389a4d8bca2990e873aa358379cc246326ad7342b58cea932cc4e9f98cfd6aa57946bce3faf20ca7e66b9985c90399e8d741f5f0c443f6412c48d8b0aacbc4c29ef441937d6f8212c41291879dec73983a9111a116539d120e93771caca71f25d0ad4516f34d4b322c52d633e403a94c27ae88761cf4b84c0a534a400b07e835b13cc77ed839a40eab1934
                else
                  if c < 2 then
                    0x7443c50550df0ec1ce27b32a950e03b44a08d0624ccf0ccdaeb2d7e7cb4ed8ad9c678f1249d2270a74ea02e5a951da141856c72aa4b3273c638fb884a17bdcad1b487a0565398c8e93b88b46e65605ee874234aed064b3074e4f9ded4e5056b8f36f3b225bcc0c2a132aec319322e1f359d6099d59e16d2ad6a4c61b5a5adb5049c778bbd202ab5ac4619a942eec31c3db15bb8412988d963a86d9628ead0203b8b4963f141b26032e6c9a0f4d4a92ea8e65e63b92f9454666433ce0073c50862abd119e734f573cba5f0255267d945a613bdea96c6dad2f6292d8d4f7471d0b2636805c2d3ef44876a7e831bc
                  else
                    0x5eb29d9957b5e5e9f9c327fc909a6c3c29b2f3b48298ad07ad2424e32dc0a464d9514c0b777b25664aa380238dce55dd58a58e9275500af5510dd2f73f91f17e74b1cc5c24378a26858f260d0644df19621880f8d0dec58d415b7d27dd6d68ddd0d51539843cd1270a3ad215e211643f84d2ce88c58aaac048d1940211deda65c9765878b105f0a1580bb961f06ada9bace13ade1a30ac85b500055167341cbf01b25838ebd64e902a88c550a04700c9e10d77c1c3a7c01fbb3214fccba771d0acd058b57f1ade2c9b9373eff083e67308f2b207566c1f147b98575ea4b9e5ce22194474811e1c9f37f38d4072
              else
                if b < 11 then
                  if c < 1 then
                    0x60668e1177d1985b109fb68497286aa5f5247de3206ad7d66e053a887b16dc3f27aec3e48f17a93dcb3815446bd89c174e67b7994ec19331a95b3eea3887aa9c8d9baf13cf05a19df248dd7aa6a0e0b555ee0204b1134d2ee0910f3c76e2f1513c5f338b0b3289c5078e908b3fc72c09b9f530401d7d27015ba1520b94a689bf15e404d7d867cd3aa6944a0eb57d5839e2c3ae896dd716f8413d92eab343e19acf382b752f713c73adc5a5019d9d11b3a30893eae213b34ce659338127da9094259d8563cb210e02f386317235a2f12d06b92cf678e16449b95a619377fab13b9bbe70f693b38fc747a39de7b4
                  else
                    0x5828ab50b62764298e9a8f2899a10e29c4df3e7dd09c87533f1342ad184bd718385d3d5ae25dfbd24b2657b156314d901ce1da1f3d2728d2fb54ccdf1137fb19313c927340bf351a41395f2f35108b9d0d691b7626168fda955163148d34f65f58bbeda482c47284de1c52e1cdb199d7bc9d27692de2c738ef84ee807428e3326cdcf3cb38d82add4e0f1c788c1d0a6c7951d28485ab139008621df3783528f2e0788753475b60110005ab9fa830f1310f6e3e66b0a68ae2c3ddae9e2be6700f821991bee2e1c1ca4743a15c42689cbb74f43d119fea74fb7f5a27267e5a1325981b4e3ad063873f27b9850254
                else
                  0xb55d31e5b59706b82b03acaa73300ef09b789c08eb2ce933269586d46839073149ade12180be090d5547f1d009338759f388ccec628b5e271f7edee46acadd4519e68f823ca43dc6bd94b1eadcaae6c47ccb61b5a5e15f3118fa1f86e8260186bf0c889aa585965195b74945344497804c161f761dbca4f89340ebb7348335dec533206a4448b9a85e68c9c91f16a91f7527d4ee0d9378546a922523dc3507c9acb4172950c9f8f8df712e90a9f372f3c1832c75c25ce5e881545cf3d4635229ad40b4b4c1024066c4570e18a9260f276735b9068e489c661c274c6e25d112e234d771f0af21d5d3756772a584
        else
          if b < 5 then
            if b < 2 then
              if b < 1 then
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0xf09b77d3462de9cb581462a2af17671939ee06fb6dc714d26f4cd48576c50ef9088aa921a0b89d7b74ae15e65df02459384e6fb616a03b83759e32e4b999526c39977f4b99af205d6cfac88734537baf1ccefa5f2e57565d61a9d6e64c1f176cb15752cec3e9a15a30b319e29458ec5c378b3a297b24c6b77c2bb689cee32344a78923d0d75c1f3181f4bf37124762355da2a64fa33bec619103be60127cfc26b9b212976065498a0e8eef1e149fc4063c733817c8c4412844b23e8b209184586ace289e0a1ef0287105196fa1e2ed6dd40064f126dfb6b94bce2e5f52ac945d130b09b2e465e7e81409025422
                    else
                      0x6aedb93b4a0d4f57a04a7521cb3a66ae36d59b43b7e0372a4766c4d565d3937606a5258c8572330ad76349059a84ac1cb76ad9629a02c4b36840c98483633c262b125ea89877bd11f242c2ded1f02850e4b29f27a810b2e9b50d0233716dc7e869f5c6653ab72b68a5b6d02e5e3171b679b00d920a4d816c5181935b2c97059d5d2072372aab1fe066384ab6ede8e4aa1f7db12c97f744a03cf00061af9f0474f853e3beed4bc445219a9a432c05e3c0f9b7612f4f12879f5117e28212edd431a56edb759b0c7b646daedc500d783685c60b895dbb35c04142a4345f4e25461d1fb75a4c0e01e86d9a2a460ec4
                  else
                    if c < 3 then
                      0xa51035612b295d683073c2f3d5f7c7d76ad811a1ef790557da0b79da764810eaca36dda88ce453cf5cf9b2725d001e8537214aa33703611a551579c60b8bd898c26a933cc1a95e4dc540f527a56a51220891e18d16270f6a0a4aaa70c780a8195fc8cda7791fc06724a5d8b8db5dabd078cbb393a9c10c07e9b74d6f5e226e7d2d31549406a71646e9db24e5afba4b6b08d25d00b3781a71685ba71b5c5b440067ae2ccaf6ec7a5dc63bddb9124e4984726728021ca76050b4d8986b2b2277012fc74bedb4bb815ae695e077888ade434e833c924ca2aedcf28ac53de0adbf68c3ae4d37811780bef401701ef9
                    else
                      if c < 4 then
                        0x10f54804151011325d5af3e6d057450766dd5d3c2b65448ac2cbd4d176e32fc8db889a3a4a8b51bb8348f1210c5192dabc0b49d73a32c437e0ad45a205ec2119fa4815c9e8a857b54f520db091ea77b4cbe0e760f34c0daba023c121812ccd373f6a6111fb299b4d088822830e6c331b2982bd63927d8a476ea5fa8bc0dc6e46cbe8dbdb9ba30eae72a7eaede1e9439e874d20de0af2501a1e3c24badfa7417ab34cb5f9715ebd73d28c464151f45b0d7326640903a983b9776aaf49c728e02bc41703687d0f77172f7d7d10245d9d04d8111de437151ed0ab6821a5fd2a9ec63c4ccef698719c96373915e7c4
                      else
                        0xe9bc78e05aafb67ad2941ad1579b221911b7ea50229e8c886efbd95770f06394e4e58845e905d838bf261d476db6dd5c1c20ad351ecb78dd064c7852227b5e03725c039abc9864a8173093d1be4bca4a4111602dc29759ddf2c68e9685a4eccbc8aaf958ae91e921913cd4e6a8214f746599c372db41530ed4b1767bb61f3e4daee87dde3ae5b748409beae18c27026a058e938b9bc38a14f7a28c87bfbe20286da11004edd16933da7d1d3e3829a889cfd2972272f0d3ce9374d9c21ad05163705ddd85af112e7d3763005b5461292225069e4791721837558684dcecb7553673d8878f5da13919f9d206c803
                else
                  if c < 8 then
                    if c < 6 then
                      0xd2c95b0427959ba50d58cafb8664cfa3622e5a612b7919ddf2b94a20e7eb9efaf5ed281d63373180ac34c266b7e7569620a92a411227082dce0a2b6489413ce12e906c33a646b31e98392495362568b92275e8d43e8671e21df59a6ed525ab048629118d9c451e216ab54b68ac9d6a4014704818c0e7a072b885d7d448c9be11172006f424524ac526c2aaf293f27a120760935f36dbdb60708c00f1546c0234665421ab805e7726cc4d495505f8bde6a49980ae1a2694a044d3d972f09e80d438569a04ed71a6b622a629145ed4547798ca3ece65c07e3cd825148e3da270868f6c218337217516aefccd67b7
                    else
                      if c < 7 then
                        0x4787ce1d12e0e404b4468329dc8e25e97b63d13df1a10c17ce836befcda0e7741549c4715d5193cf27a909996d26704870cf1e1f58e2eed95fbeac3083c07618f690eab759df536da99cf902477112d8faccc3df38988aee7d237f2008b38b0115451bb2b03518b59fc2da7462b891c90956c1771f2593eaa3773a3de354e2f5bc54691b2b87f9b824715539b46c275e49416edf91eaa42c8609c65b406c3a42e327c87eccd563c70592d3db88ef6a11fcd5d82d5651e124eef3e787719481f0efaf237cac0d4b06c7b4160846d222d8f0834f5b38211ef762713756f2091890b19b16dbb56cbbbf57ad477042
                      else
                        0x608db551362c55dbf57f722a7c17b5ee492cc30bd28f80a389ca8090df310777564badcec35728c25333a898cc459e2eb9336a874782b1c284bb44e5cfc93aad16326238540bcc55242819622046d7bbf842c8c6e91de79bb1077728ede375ec79d10ea18bd012e53513552f404dc4aaa54e84182b75c6d7dbcaf197082e0a3c1fc200d4cf0ab1e813573e7562afad511da40147ac980498b25b2ac81c548174c9477332e29f66f04a6e297cc2822cb5b768fec1773a2d6d754e8926db565a0f07791cde7312021954af59bbcc5818edb40179dd89aba95bc5d1ebe4f7e96392b09c923827ae527b970c296c1e
                  else
                    if c < 9 then
                      0x95e962c8fe6929ba24656c962b0bb3aac2c798f5eed11aa65611a90a1b1f66a5a45a71d77d7dee3385021cab40f1be9fdba6044832ab4d39cde948d6ef90458ca288e44d402c845426d25f1261c058b1d072e0b1adc5d2764e4455610c1ca25f20cef72da4dc1536d22e463344e557a5ec95261404033e1505ddf978d1f37edbef94e4c998ef202ea93874783bb0dcec8b48074194c038f01c4438137c7aadd164029b9d401161c0e375d2c6f7d63369a7f1245f4faf07877c25aa800c7a179842eac0b1536a601c9940461cf2ea5288de80216e142f43bbd6168c878d9aeb14ab0169a594a096c554599a7dd5
                    else
                      if c < 10 then
                        0xcc58725169fbd443d8a34a8e7957da5efb9907721166f7a1f35d7557016db8df21d0f4b52541a9099667efc02fb633491f686a82a57650038bdf276a1d53f8c021b5d931ef04ae6068d71abe0e14c984a27528d857cbd67a23c341480771a1869af4eeb1aa2433c237ce80547f94e3a7b2c838fb798a627ba91036bd7428699e8aef6d89274f029bb85e01b41a08f3edb2f3a6b1b0390b0261bedc947fa19fd645f1e11553ce2aac5ecb7b7dd9ceecdc57058e9730a626ca38ad9eb9e5b0635dcd2be46f8f34d9d727aa02f8d942433a814de6889de83de942c14ed379266e12884755d7486e3155a95f021ce5
                      else
                        0xae81b66854ac947611efc0c0eecca5ee2867a3af2479227548e627bdd6ef5b91540dd9b7923e1f5ddb70474417f363cb725ddf78a711a7069e3e38bc1ccb89b3b49de291d3cade985d6eb8baba8ea032354e529201a38469124705ab51359eb10b512a810f1c52aedb5a100f8ac5129c2d32620217d2ebe70382141860405a716f2a7bb9bae1ebaf229ecca972f1ab0c3ebaf39e4c282de201d6bb3c84a914f25c25f10454a98a5acb49237e14aab80bd8b685466cfbe5dae7f84e555e012d2ed86861884793936af1dfb9c5d920657a096854cb6e9a92d45b28198a33747641ad50e991d3989fbe71158f9f22
              else
                if c < 5 then
                  if c < 2 then
                    if c < 1 then
                      0x6387bae725c7a994752c32235d0a0c09e9b2e517f23ee94b06bdace758906ef94ef02b184913cfb44b5f4c21656c0c4dbbc989919cb3e986b932d9dc30f772f2b540d67d27d381d2c088a470b635d1cbd1a0d6a1ca808f693d79a13d3c57aca7235d58a56b6782c2cdca8aad54a6f33846ac2053440525f71baf2567b633293a004632ade271d60a9902c93a3619fb57d80e265522821cfc1673c4d74e4b1224416f36217a95d3645b2d4e131201c2e3ea3a31f53369c487921ecf1872c4831b0b0ee76abeab4b721d3a65c3b195e840040fb5d3d066b236a0046adb9313c4b689ec62a8c4c6a92b62f23db577
                    else
                      0x911c0daa4adc858b552131debb660eeef2cc4208c74dc4da49d1953fc874a9655ff3c4c825762277226f8f4272a4c7da7403e34676e14dd4aa233a247cb58887325c46e2e679f316f23990480843cce6e0531742c453cf31d050e653c7d3b38b9225380dd8125e562f5e6df39ecce5e60d9803936a1850976025126c38e5ad594e6b7db61eaf3876941112126c5890cfc1b253e8dad8ebcb0127877b22bd4b17cbacf00cd492d94c8af430e943b1072e07aba5b937be5a9b490e718be5cd2010a0a6a08a91629156326180d5e443c04e33f32b81e79ca4aeb79b6329ebc2c55c17a36da18ce7118c861d041491
                  else
                    if c < 3 then
                      0x9d48aac769ed2f85531741dbb3481e55bac86a140386d2f27a8a05a0f0f58f9cb5a4e709a0e48a1da0c902f9089a7f1a4f8a04881602bd9b0d8d84944358184de0219bbec55395248efce0647a75eab942e88e0edfcc2fcc82cf67424d70c30dbd04188d27e4401c1e786133e147765e18b60f63ea518c4cb16ba0c411a84dc5b61bca89b45c047729954d4961a113d66b5ee244a1556a878f2c63992597eaf0b0a97611cb1ac36ba08ad34a0b482896a44628b284ec59ce321530baad3324ef5a1c17cee2f68ed469967ad96912f0159a5bd7cf0e55290c9ecc1258188728295d87809779d59f2aab63194160
                    else
                      if c < 4 then
                        0xa8081794958d1936b0484d0f120c1c16ef07c033004f333544e2b7509a692732c124c6ee104d33da398ca9731e154ea6a9a531283d2fab00b0d11e5dd771232ad26f8c6a5502411bde37298536b31b43f87a975d49522972e5c66aea592fadb3794a0c6b4e83aead41bf0e8fc2473273454310c161ae5efa64955729fc41a331e02fa9e595896376459c6bc38c35e962bc19ec0a8226a109606f033ca040b95b28669c4c88b47384182bd7d193351c7ede9d11d5cf67195e72ceee311f39af2aeb931b1653db3241f9c3787ca60daa3075bc960b38dd765497628622136fecacf809069ce018cd5ea378beaba6
                      else
                        0xe3ce18c868d60a78f990d1b6d508a2dc1c894e38015486c0c4d2cb55cb25187f0e167eb3f2069320f8bbeb78ecf0cb99c3a21c615e771057d37640137486edc16603070d5bb805d2b70e972906242f57e176630eed022ea97a6734de844dc621dc9cf21f04b2f365840c9a83ba63dcdf294ac8bd1904602fa9be2aefacd2e26bdce1a9b2759379f2b7f06c070195fea09689d3308d95954565e2ca76ee5a88bc2f3b7a3e09d6af2ce961ddadd43abc80396980a160ec431733ccd118cde42bc9d8ebc451a74dd876d51c63dbcd9329b0d3fb6222b9796810ce900610decfb41d83f3600758a4c3980aad98926a
                else
                  if c < 7 then
                    if c < 6 then
                      0xab948dcc8a06236ec935b5fcc0af38a5ced20dd6b985375515ed96618173de9ef4165a9e6a7c60d09c8e52692f199661069018a361ad10d6ecc6a443c7c54c48f0158abaee60d2109463341d30007da543a48311b312994c39c815fb58e33b9552b1a7e1c0cf97bdd0c6cf15b4f7b3308dfb2b05de2318ad872bc8dcd2c3e183ae8b4a9e0ea30604a1c7501e3c94fdc88c20f9e65bce996014a619b6db91d97644baba63b673c08801b4da1fc43b5c075e9f25c2b8cd882e1a1d430cb6726078888469a431e76b3d1ab95a73501d8fb45f14b2a07a6eec5b243cf2258032b5e4a76cf48d0bb3880fb5b5713b61
                    else
                      0x1db880310789c4179a5cd08b390d506df49f33a05779db2e48001396a5da77c1d67f55ef4a5c1a4ba596dfbcc9bb0bdb6d2b24a0fd1a70a9fb539d56c83ca38d2ae47c3a8eb721c66ce5ada1a75519b64dc4d143cb8a559e042ca9a39d39a4322e9f386c31b58056ad7943939da7ae837a00ea45e53a2748ebcbcba1985d4784c26d99f4421b9c2e9aae94c6b11345d8029892f00ac1ab48381e5ae977b0dadb56dbd6d6a4a3532d8b1eaaec2587a2bad2538bd670aa8668279ebd207724640c151cc105a27cbe82ac76e72dc2725b9a50715d97d28acbd2da8de0294563b2e456287d681c78298c81d9ae3303
                  else
                    if c < 8 then
                      0x71055f7fc2f812db83e88ec0c1a6750c1c564cc9f66add35e3a05377032772ea88471bc61fb6d8ce43d85aa824eef7935809c589cbb5ef4a8beb64104f8704f2e054bb49b1ed119c276c22e0a35cd83580b798163147579ce837cabd92d343310dc12b09f1ce084ca5c4c2b68f432a7b004ad0393c4451a6aa55cc8730f8b1a24358a3cf177c8e6b6a243839849b534d91490243c23189875e243ed511a860bea3b2a238f26d16b2d44e86eecd10a4d154a831051b939a82c9c0b5b774dccbd955050db30e808c7132ac35dc42324b2de61498ad3bd74a4b1897f43363c86b13e16479646b7a0dbccb558d7991
                    else
                      if c < 9 then
                        0x57314fc7964821990a5d941ddc6529b5e0852849589ba6b292f403d2dd0ade1bc883636760adc7408ac87389af52d8492e5f247c98860fa8f7a36ce10f59ccd5d529a864d6d9a62fdae29420e08cc609021bb151173102c817b481c34864524aa1b486bda2ae49388e0788bc610d8f7f1a3ae06bb7bb419c73075eb95abb10d4cdd87278462c187a25a55999e05b14a415c66b07a9c3bcd5f37a2f16255d75b28e2b1ddf081d3eb091671486aae5398c18ba3a6270844506e9352671045881b967bafccdfb7cc39bb300473aa907555701a716a242c549abd97d45d04794d1e41281ed68da4343116ef1e80b15
                      else
                        0xa72d299c42e8cdcd78187b2a24ad0690663145c2b6661791bf13a905b0812100b1d2432f101cf739c9521177e09e80c3939294c28c07370585ccc6fa04b9b1e667091fb7fa3db0a1970517ec0d03031ea20882ec039e74d718bb45d2e4e44247072af52c41e498099e315cb90136ba45be6e394d0c462a363a2f338735fc2e5d05a393fae9a50230088f9e1b4abae6aeb329b5aa026534088d0d234a8f3662bb5bfa7a04d85dd8d0ee0b96d4c6b51b55747cfc015421738331a934144c3b4cf624b4ae01ca478cf517ba8062e1c736c680e505cab6d27a77c2e40b5222bca706f49d290dd8f933c25570ed2559
            else
              if b < 3 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x21ecabe36dbbad3ecd3c9732134e653b8f151209a7edf3278fa436870044dc0e9b12bcb591accb59a9e37c29574b5997be60ce082a3b3229186a95c84896b36676f7efa3f9e12935c40a6061a1494fa566a7ca4d34edf3a9e2aee92d146dcb847a21e6686c79d23a42269aac9129e52685067e530362ecb014c82ab446a10527a7f30d526350c1a4e017572edfa012657541b5d8c15f692812826922c06e51557448c1baa491ec11b0d816806e6ee6e51cbd7eb40083bc8c569c752b576726406a6bb7ba7b7961b94524cecac92c87d4fec58b0b7825e8f9ba5adb5451c831dcc7d713bbcb94e632b2882b1468
                    else
                      0xd030ef95ca0dcd22d2c55ac61f54dcf07486eceb4da70294556859ebb18fdb1a4b342169ad13a5220cde0ba7cd8a88b2d0ba0dd33d0fcd4b9c475bbcbf7966e99b41edd6daad76403ec2a2f3c2a68da607ba66d4c54911b23414827b36eb9e11805c0bbaee0b2a7a6ef24013cd0e51cd3e8f2dfbd0b13830645d2563706b6c2c822c68b16596150cb5ad5d45617cd58d636172d785427ebe8c741e21a315935560c25c983cf18bf1b0da0fd2b4263b6002c26625c641d8abbd8635bd69a421a3a70d2716fd06c6c5da5e860f2403e3432eb216f1e43c5db770244b65e7240cce688b56999f306d1eb684150729
                  else
                    if c < 3 then
                      0xed0f28e2d5a184a849df6e4638bbb37e69b701c8ba4acdb27ca1da9dc65825dcc9d81b08a19593b364af6edba520086b4fbd8f100d36e4f98181ec84e4e08f885cc9142e48b26bc8f19bcd7809d077a8bb37c31079691745ad001e74b1483da6bf6c2c25fb174a3b953e14c62ca72c96018aa23d0749545d810b267e247118454ee962f12993e534b2501e57b72fca6a1e7806119b93257576d8b8db1d979c25e83c69cecfb0c2ac1f9ccca8cd5c89176d35b6dd7153c42acd3b592517e13d1917461bb62edeb5cd1967caaa6c4063a33bf21efcfc2347902cb2a3002ca7d74412b61c025244210f69a5165856
                    else
                      0xf262d1475179800ddd16249c2e8cce3ae9844afd4d0dea1652d530c78d5874be839e53e551262b7c78dc018a0dc715f84c20b1da087a6ef968e01df1462152580ab48c42d501db6345865bae5cdf1a9edb8b0d36e87ee6acb9cbe6b2f68800084e98117951e83474bc420181d91c420a7476821ef722ad97ad51dc6203fa065c04e63e0642ccd7aca9436f3bee0b6c23163ed2e5b280336a50d399283e46bc61ae7316a9a1860b73786f232f48d004d4fbf2221d412a58c794b833bb56ae7078ba11e4498019388d0d28132f495c8045709e9551520e2f24a69465212ac1abb8874aead5a7b1a759b147ce52fa
                else
                  if c < 6 then
                    if c < 5 then
                      0xca018b7df20c387c75e228929c1dd055c5078b909cbce64a132091ca6d4c13265b6cfd0770d2868291b5143244a2c9ea0f3e751eb1f598e61e34a73c3c67c1ed7978972791c6a66b20befa71b01c71f1556b08cbb45b68a155897fb816aa39a410b548d9e03114a82a7ea5806c1e93c18b837b4a32136d43e89ae180d142d2f3f036236140fb6fb803707f8ee180c29bce9a1731991b4f496458d165a14e087d5b0171db260e097a290275c274ade7589b70e26580ab51717d7be14db140a267559b0d9f22e4558c9e040e81bb63a1b8e9c9331127da4623db148bc59245c9c66d941c3a6369a8befafaeafac4
                    else
                      0x75af1e6e53a71c888f87921d989c81974148dcd178a614a5a691a2659dc808ab39c223efe5ada54cdc03ac4e88e446dcb08e1f386a4b4f757186e9f8ce8a1f6d12af932d68064e340434b2ccbd5750ca20e85b57330f37068b588ea6ea10e0c6c50af4e9b1553e6779c62b61c06176cc7bd49f389a2d256801380add414ca95ab7026c050fa58fdd5a1ef2d47a4a453c3780c76e1cd5205777b7bc31ac5314d07e3ca6e4ec3ef101e2c451279556edcc998272ca28ba31b961779ef84c4e7a23c5654ec1a5235a6f2b9e5303dbb1a60d735d088d91cc8dd93d26bccfab30a6025ea9e204a61af8dc8cabf2419f
                  else
                    if c < 7 then
                      0x76e5c311fde2f1d936a91432e46d60c17ae793128ed097b46a8318f07a22b0055050b2266f3939e72829739420ed22d3c57e2fe2b8aab2a80545d1f64537a77aa099cd2bf1b8ea0045cc27c40eb67eab8786848ed32237e96ec3b0cc121d26faf3b471dd389d412f17622937e09a70376362455b62d00513a743937c176e30bbae00417be6635093ab19c47a612c6309236331adfd90a911c095a79b559edb56f9dd8038d8349183709079218525d684ca947621a941ea5f85577935a07cb6c5a77695f17ea2aeb737cfa6e16e335e8358aa16768e2d66866034cb7e07c44cd3ada6b637ba14f42b373363cc6e
                    else
                      if c < 8 then
                        0xf0fe9d8e6e857948b120784fd936a2e448269534dea2fa4118800dee10ee369ed03f77db2348dff1890c51a464e8486a43380de203d871e96c7c709bc0c36ab7b9c0c5a376f2c0d8b46b098444b0d3b5b303436057ab5750e10b63b230e13201083ab7e3babcb8fe9f01707279e48f274be1e1b8b7ccf2c35cb5d3e993855c54f3d2fe0b2990dee25dc2a239736ecba64d4915276bfc1eb48fe2bc6d92eb81210cbc483d4a9b8633ef7e23b093f330486d3035b2d9fae59ec2c99d6cc0055e23193ba6510908e2686c90dd851a5bf92f623b24a81ceaac13b655e19e16488e7eb653ae9138d5d85f2f1f1f4508
                      else
                        0x6da12e6d9c9217914f5a40cfc5651c87aa131d77aa8b9b431682615c128954cc16362727e54f19ebaf1c82ca6dd62b67382795110acb6541e4c8bb19227893d6600f51bcf888d2e66c1a1a8c97e6ad880c0380864b450f1d9162ee1ecf7c83753f1ca5373e076bb96308fbcb81d1425e6ad1ae3e86c41580db088f59a043835acf2854a0ad2ee91ae3c88ec3cb9dcc0938029555f15647ae1d172ecf7a44302c1aa0e76e16ce874d7250fb509d605eccd1da9e217af180a554348261d1400946877d334f106c0df5cd1ab5ab925e616bbb5b2628ab6ca6ab5c3a165da20709fdd1e487b9efb36f6e986cc60129
              else
                if b < 4 then
                  if c < 4 then
                    if c < 2 then
                      if c < 1 then
                        0xeac1dc4666b8b8ba929ec35c51ed9c1c5bfbcec71d0282b88df883a1124d41b64a525ecc23c2a2c5c9e9831e3c1a428b41dde35424d940696da201771dbd2cc75c126fc1f31eda2e227591e331746a38cd95045e523cce8084b03ccda64f5a38a8b25e71219b1c274b160349c2054fc74a138cd1c3d07a9c1d9e85b418c5ba8ea065c2d25e111d5c0b9355e9369631c010ee67a3680ec62428cc479fc45c537b91d594ee537e1571de73e3acbd2f7d49cf7398967c3b4936f6b0f27896e8996f1153254ee38acbca1589af0368a12ad5d8021f0c1772e5ca3192f54f046e39d3e31d9b6a0783870cd343cc911d
                      else
                        0x7cb647991b78d8075b4eaeda2abb7a1765ec151eb8bf44a41dd14ada50da0972a42a938d113348bafdc9c1c32612ad080535925629a0316d531d1b15c93e0ed899d85778b063ac8a2813103bad362a0c6c471b457cb9c0ecf202ae6d0f45221d2a4522055005d92ce1597785818f137f1327c77de95f5361e50916d4cd724519d101f8802c88162a4878ad55486136851d31fa350eec4f119967115c881263a32ce89938199d83884c1b2737b727da35df78f122ee7c23538b27160d2f988df6d317ed5a59a320152f30871b152d57af45373fad9256008516d6436cca397664ae60becb7510c44b88eadb55a9
                    else
                      if c < 3 then
                        0xe8edf9aa82af070c37966270a65ba41d0dd26a41dc1c4c3018462c094cfb03178fa6da2c30930ca900641627aaa62aacb93c36ce19a1b6a87674c27550da1159365e7b6b97be0c37e138c28cb24abe2a1b99d10a2c50b8d29b427d2cf29a0acfd9dc0d4e361e5d026ee8056103b4a0d9ac43dc271a3f7e3577a8619a6ab3d6880d24274d429a257cd6fa2f076fea9385107393453360ad2d479cd4c235f6128266af6acec111e1555d860842b1c03ca2d824110bbc8183c128a922d66e75fa003a7f3a547899e23742d576071ce27526f7219d2628405a5b87814c6dea77d68df8d8fccd9bb87179a2f1a5b5ca
                      else
                        0x63403b840e339eec782021680fa61e59d92a69881f9ca57c492aa55eedd41f427012981dda0b7983054a6d3d040ce919307e6a0cf870deaab0d00b108b96b25ec8d5630b17b6ccbccdc20ba36672af925424d4a8201a235c0c0d01621dab3de9c43e43490a1d2662f19c769455782f3c142df00b40b5e71018d68a3b2304be9ac4dc329136034612b30f00c8544552f6c686821985959f966805d8bb6d1bf33f502d9d5e5fba40e3537b53c239b4d7329e894536b48cdb6e952c8d1bd069e3f645fb9aca1e1c73b6ab4545b5ed1df28811ba4321bba759ac682e763f25f80507376d7b71648333864f329064c1
                  else
                    if c < 6 then
                      if c < 5 then
                        0xdafac661b12b7185386866b95cf7f5a5dbd7aa00794e6b6f4d51a5b013f797c1e6d3737a3ce916c7995c0a44f008401d1877b42afd671d182d5085b5df32b4add9a9e717c9223616170d4cd6d40c34b1a954932987bc276ce48e5b0ccd6b490892cbf9c173f9a9c50ec066fb822a729f78b4b717e91ac738881535064b944ea70f58a912cb58d7caf87a1e74809fb3c50a4c1402294eba0697972bcabf78d02c6a06e950a2cb9320a16ec9aa1a8c99f447bdc28a9c351ba55940bc46e80fcd721405468ba371002eb9dc11ae6cdae6c1e40531f1ab5f198c5c5df799912d5da100e18ca671408351d9866cd6d9
                      else
                        0xb0938d84582979586f2f9958ef2e7406aa14b8a7bbeea7f6861c00610d1b180c54d46273d2fcadeafc27dd5de95cc5324c0f2f70cd9f3337d2164996e9f3fa53128c336cc85ed41fcfc252206a750273554763262a8ce78ca180d82457eb13adcfb71193c99d5d9b5126907a6d116906e583c21dc24eec4ce1149139760ac0e8d7089e221ef1c3e9a7b70de4781d1238a1c21e14f32a1267b728edd34331961baa4f0f7c4ddfb4e731cd8a683722beaade6cbb926693e861e0eb7d10437412655e846a6f113cac8c67d306606cfa729d9f159a09615b48d2e92c641d187a0df54fb30553121dd7d85a37db45a0
                    else
                      if c < 7 then
                        0xedd30bbd76d2af61188e94f7daf956c175d306c95a68da8c15e97bb3392c1af28eab2b27a0c1faa443402219344235eec5a1b91197944113ed4802b3c1ed6b25c0eb8213ac8a78fc08d281dd469362ae0d8d3614caed4816336888649301eba49f7de575d9e59530ddc3c1f85207f0301b3b0f619d863407b554a377bb12c10e23e1179474d3f035f4a4b0155826b05c94d5590b3062cec4ccac29c77717f09e80a7569cf54c9925936b6d63c299e0d8bc5eb6ab38b919c8f1f0504b92e465202ded85a97192e86f2f9a0f14b9fb68bd8c14dfbc917752c1b8b9c0a8490106a38f5df41b7085936c0ca490b134
                      else
                        0x5a21b0da0c92ca61423c9a0e053d48842949291a12d1c2a7ca19f65900a44f43130b3d44c0dcde82ac6fd660728661a10399b5c0ba3ad494b093210fd5329aa850ee405d69585ec060291ed7b9f8a6b1d99ecaa3b79b1c9ee29f159921c66007c5729c8717243ac80ec9ac6b116a198a9f3bdebaa63de67a178c46d0281589a078ba443b9b1a9e3b80fbdc3af07bc60142736f48c9a710fc70478da587431f3424a5d18d361476074edd622ef3109cd140cf855b478b980d3ac2975a74bf9e1876cd997e23f0a4d74832a46dacbdc6c88d4c15cb035208800d0b41de61cde60469dd80b5ef106383ba8c8e46f5
                else
                  if c < 3 then
                    if c < 1 then
                      0x28bd9ac7b364be7f2e5491b446b45c8ec256511d56b2b95a7ed051c0b302d3ce015e13141c2bab37bb909af41d4811603eba25b831dbbea912952da084577687addcb94db4d4c06a7b03e5ac3c818641a9976768ce5b0811d239293cb59010ba78d58fd96323cda1d63cb2aba2cb98a2dac1267769bec8207c4d78efc44668b5ea5fb8b251bd62af48b0369a20d6a3978f5d1f96bf27f2a427a7232aa03b9c719c01a343465f1cfc331f32bdb0064af8e0630a4997bb04d7b66c3523003841163f4dc38b0d980acd4739ebd17dc30dacc2c0caf124d95620d490b92444c89a6988a652eca1ad852dc5a17e5b9a
                    else
                      if c < 2 then
                        0x39a0d719d0fa937262eaf4096fc622492cdf1d03cf0350d50fbedc352ea8b3866ba07a469cfefb1a7af650ac8362be1b721be1c5bccca2c6923ef0cdea369c5a87443af1e2317f3c18a1c52acbb9b256b61a2bd0c8606c89a52b98081140f2125ead5776c1c7cae7a23f714142d1fac0dabc13679e2c8b5e4c54b827025f7c94b97aa1f139d0a46423f9a30cef3bc32ea95908b6c044a0c2d9119dbcf22a980245eb923e620abde7366a02d298734ba48d2d30fad10c8575123ba200ed001c0adb96e10458d16697783eca2536dc1e7c5543bc96ebda6008494a5005db213dd136f1bdab59db43b88b321ea293
                      else
                        0xb95a327eeafa61fba13d84501a7779c79cc1319cefd3b14b34211565410c0fa4f12df81f9887f0b8488ecc7d9d615eb800729fae4b8906388168d7ae3ca80f6f0e720c22c8128d819eb0ca50e6ae093987124e10cd51f5bab167ace4790715679c53470cc246ec61aedca4514b37d826ea38545650533e5b3b913955c7a805e66ac845414c4c2113089ab0f421b844b356c6d237c5d8c52c13aeec71c78e500bc20d6f238e628d0b5cc689301b48a1c01b488651d0e61b4dd1adf107957605ecb1abae9285097e5bd90ce7398581ebd40dc4ca2723cf942aa637a125829e3fcdc1c6110227795a9e99b960e082
                  else
                    if c < 5 then
                      if c < 4 then
                        0x52c4c906cb007437a0c0ceb49fbe507998901385bbf162736d9b828a5afcecdb7b8e8230f54704e9166eeade57edd749c80717894479166f6ca44c8e0615657c73b70189e084178c9f0a5bab9597de9bb9284eb83251bd02440cb190311b77c2d6587b8367a3cb690381863a5619892553697b9e724e3ab76547a477deda164cd9b5716486d34e3ce1f8586e2eeff2dce37ea409e27201736cd7053295c23e8fc52c34693c05d4664a35d8e9a220acf1d6355e6622adcc78b2c2aa1af45cadca88329f08df6ede700763a82adeb719cbd26d169471f531c6d9e78f3135a4ca7deb63d75a6914e5f7722488d39
                      else
                        0x8db85c198d5b646b857a8d5fc779c2668945a2c1d71cb18e0ef0290bc3a6b31ee149752f061e301ee846a8345c185499ba16086e83c6c8b402009748c89eac12628adc61357517e4a8120c2f17fa39ebafaa949e3e757c630b2ff13aa1e195d60f8961e0ca902d0cf2042a3ccd87e9a54eea6e5650a0738b2dcd2971becc75ab63ec4829a938255453469db08010b019b57b6ea989ab89b944d6587255fa08be46529a90c55bc3c060199d20d4428f88c3433046606ac92807c8af23966e02a7e77d1f6f6538bbb57c909d91500daf33ac2ff0fd583ef54f5a73de3474855680c711a47cde06388d6a54f11eac
                    else
                      if c < 6 then
                        0x9f5bb292f717215da4068b836120fbb403517dd0540fbb3126a91dd65084d4fc8101d39f2e19770666f4ef9d67e16c6f92cee358e068c67209e298e3318a1eb02c526814cbc16ce8d917e448bb7a70ed001d2123c68cdb0d37ca5270213231a151c4f1062e6f68575740dea44cdb472364518408de2ce213f22c1c34959a2f99e56540ce50c43a44f191dfa7f00a3561b74dc4e6fbf0e130d6879c5d511d40c207a1ed07550aed731ce8955ce7d4218c5b11c4d3cabe5662ec8f9c4cfb77840848b8857882296b8da4a0a3c8789f1031445f4835075fc18663bb1dbc1c6588b358dee8270908d8eae3b4459294
                      else
                        0x9576efb4f11c00bbdcd6e22cc90e66e7c33b68708f49a56e3851bbc4f572c477e99a60b86b2e297327decb69677583f8c22acbb5bde69b99b23b7e7179172c6dde719bbe61ed7282c1ae4d557d724537f7146179e90d0cbc589be5cef89d487c36bc82cac8ab703319415a19e00bd7458d82db19987f4b79e49b4b21e4628b81e32ba26a749f3631f030cf6133cb17e44f6c1baf635562566bab1b3318aecc16b14502f4b8d52a4f7ca58c32f09e4e196dcad9045968447f75427660183075b7f06a9d5189dfcb55304196321df9264b83f3a300986884f45d54cb2ea05434eec17b96bc856451b023f392e582
          else
            if b < 8 then
              if b < 6 then
                if c < 3 then
                  if c < 1 then
                    0x7d3ca60397d28961e0ec3ce4d366efeeee6a083545e83b8e3db8838e16c37e93c65d3dad7c1e8a21c3b4d9cb8f7ccb6025dbeb90f4cd4a10c675499e4087884ad4a9d9d161db0e99a5a3094f8f1be8e455d07e5a2f3c56adcb8e7c33b809810e7ea3fa952c264266f6bf9b69cf2b5388408f59d6c4a1dd1c2d814f1e4557308a2ecc168c192e30320ef2923a0d4135f66cf9a82b68fa273b7a9db310ec262bcb7346eab6cf8fa5a8eb7741b4a6b4e76c8581403005011bb19631432375d3a6740812fbba3b28569637384c694784c2d4c6c19e6ec951a6317d48cd766e495f102267419aa4a27b7dc11aa5b243
                  else
                    if c < 2 then
                      0xb0472886614b7ae21cc833a26e32c081ff309ebbdf3d85d3dd9598e73c83c6b98f055acb334808c2649a93a730e51d1c5f62e77844d1bc176dc3075cbba1342d0a6757689fc731522303931ba891c479d4b043e0f1046876bee510855014a6f99d76a9d71b38df193bea096637161d5f381bdd67edcb946b2ee71b279d8d94b42e505bc78abd8665194a2b9c14b58442ecbf1457535b8247f11818ad376e40878a8e29bb5f56220c545c470df1ad861d060509b515aa371a4abc78fd2e9d26c61eb5dd414ec6c1d1710db0b59e792eb7433882a999df64cbe208010389cebcb4a104b0dfdb3cd530c9acbb03b4
                    else
                      0x1f07a2c28a3b2b260d4d602cc045439a1be82b81855168e74e81ad474f1d94c512d11e6c624bd0e556cf52b45f655963df7a9ae3206da966aabd49272132dc95826ff12ad6c8bd36072e30732e4cefc8d633482c4ad361c85857022a54735d1de35c5fd352dfe2f5b264703c0aec7bc360c180ad0906a16e4047f0347490e0238797191b2b551bb53cf23977c1d997f1413813dc88d001dcd6085084d32045463c2de21bec2c348374992e2c874ee70e00c4a62c5256ac1c4a520e319b551d78e53a48e5f61fbe220b4a52b9d7ba4b379b5ad26b8ca1f0d1e816603f649c95224c82edbade7b22807d33dc5148
                else
                  if c < 4 then
                    0xa308a32162c2e44e4ef344726c6685305651097ea67aa87030a80f6e51d64e9f335ce6898b160b2bb76b853ec40e1e317a480ae6fc44e59d5e9af1fa0c8f1c5ee602362e6d24625555e4cd2624a2a11e321c81cdf2a7439c597ad79537892c3b275310c6b58613a13195022fbdb13aa83a2cc9a9f6a7ca42aae6d6eb88e68bc3a9cc3c52421782d7063b79e209267bd555764c82f483b73033767afb2933cf48903b41b68f8e605683782470929789d84cacdc8522a622abba6e8611c2c6b2607b3295d273c8e648207deb26e63d6f5f87b0a9a8d1dd2c4ac1d72bc501b179c1552542173a44e38a245c495d8b
                  else
                    if c < 5 then
                      0x6dd0a01a0079e0a742197011c35526e83a35a704bccf63e47ddde1a13b6d3af2b7719027bed38a358993508dcf803b6d3b3004195f052ad53a1ce73027cdb5e489f91887e7003de8de44b295ce861fbf27bf91844a4c34a40506374adcf06cf8f02b81842ed5d4f38a115a6705c81f46ad1a24a175395c0751a10f5a3e476e6d2fb2e2e704b5675e719ebe595be7c739c350a1bfb74474ac7609f24aba8c5dc0e491630ee88daadf07a6b93fb759367d361cb0037dc3f9605d87e1c88b568d4cac7eee1067910ca1086e59a411ae0ad9e1c28cd4aa41a9910cc69f657cee32a3033ea006d429b9ef678b9accdc
                    else
                      0xc336e521001e3da9e421cdda6869f2b0b3e45d2168961682eec530cda726af7e291d985342f195e92b861dc31c1c9520a90a5d360e73b3ac874c6d586f7084459c550b86216ad5d8f0f3a85c9c70b70c704146abd1629d150053127846c38d653e8ecfe2f4173801db659c6068245320b0ab3cc2407377d1861a9fbf311460d186b44b1d31080d2318b6b302b39c536ac0af238779a4f023b6a77df11895e18ee79f7ceda0cb249d91c2b18cb26b0c0c770e219f8d23598cb8f18605db3219f157ce12721d2b004a58eafedc297ea33150f64af6f077cdf35582f8baded2becba713874fb96eace44a8dcc7167
              else
                if b < 7 then
                  if c < 2 then
                    if c < 1 then
                      0x755e729f1cc54c3365a5430c0d9871351982af048d5e558fccc78db8cade7149f4bd2c9c10da748c94711dc0a3152bf725ecd445ead33f5136322e8b9206944f5556d90f383c625fb0d88572a50ea19a482741fc02a41015f36be0e1ec93ba6f3c8802283405d404cb1c6bd7e1e8c238f744e6136b255d6182a52f874b1819a2e93cecae158e56be1e4437ac97a4bdb25f77613c14592bc11d5f41c205d32140f95b04bbc44756351aee739028b8c62b302a63746233534f83ae87baa0ed711a4c641e745c129973f10b847c652bf775e614f30064ce20f27704ad3176dd809462bd249ae8355d9f43b0206327
                    else
                      0x1f3a4be1fdab570868572f072947db2c93979c09e8871f1ad3c1d4cd23c55dfc60838eb2dec7adc6be74cb5ebb2170679b9c13859e17c8a2695b5c9942b203da0c8a2ce229d2707578bd562031e426b4bc182efae70730db6ee0ca7ed4d63cef6e8084cbb75d6a8835eecdb95478cc60a9a73dc6724372b102807776dba23192618abc18f25ad4ae36381d4af97d6dafde114294bb5a111137575acdce00ba0a804018fe4404528205ad9cd808ee234dbb728457587c40504d9b5c51120947dcc6ce3ad5e806a2163c16ce7cb8ab81e40d34e04286b0dc2ad95cf72563293c7ed413999dd11d9a684e4b6f6cf8
                  else
                    if c < 3 then
                      0x53280ca0824d27c39da9e5d432a70d40b30d9e166988942de364e6a5aecbb21bd893414233273be025cec27cfc24d20d5f6d7380eb6cf30a98057e6889c0a022655254d74fcfc0c027928c00f521e19896e38e233406b0d5cd314481ef577302e562add27d13d522300d1dda5c2dcdee285670789c30009996acc5e5e0c30e05a9e8981fef80b62a97213b0274ed72010e7ca46159545966f5aaa560e86b73d1f163921d08cc3b948ec94c9069d385d9ea916dc163664d9bb19e492834bdfc72654bf53676edc5811a7524762fb583e296a735326bed2d2417c54828a75aec59d8037e6031901ade9a6ac268dd
                    else
                      if c < 4 then
                        0xdeb7655d5588bf00fb25b108cf5e5698159d60bdd09a63e9d47b5a84cf304ca995cd0e6a9505f9d7bd1e35b2dcdd1ea5c8e1015544ca11f4b418b4a331f3c6d525aca4c281ba41ad6dfa1fd574c43f7f23eb0d5ddca83825130e2dcb99f304af627be9024d9ce84d66926dc425b80cbd5c0c79a6dfa26d46d1fc20805efa6b3d182b78da06b5b8827d6829236013391f76060e25bf288c1b33eb1e93beb0e5a6d8a2a5e558ade94fe2f2ba089a226a4b6570fdc424e97177c5472e6d66f3c84415ca5d232a35be01f699e20d193ac590895d7e7c389a6143e526f7ec8d67444c117819f2add1b50d218499ece3
                      else
                        0x19cea343024618796b594801d02d60c24213187206c131cc961370cccb69ee32fba6d961e51a8bc4b3a1f045e284be6896f6726d75c1ae8c735ec90d103beb5e3120dfc24c2e58241f3f3ce2a0099bb6613e83f48ad3c926e475e9555d9c77f8c0a7f4c5e39bedb2dd3902d6817d62908f28d3b026d5a7af84508b6b1796b003a564e2483c465f902c9fbd04fc74f6bb85227c315a4b5a428142a1ab114e8ee27a37369f0dc2ed550a75b8b9c1f6acc7773cb4c87debb5871d589e6d97c468db477ac99cce11b682eb81c6f8a60270528cbbba36502a4726bd092a454059ca12e2c686f359c10ee446e6a05413
                else
                  if c < 2 then
                    if c < 1 then
                      0x1fa182808633567c43eabeb41e216a12b185b985f460ff032815a4a84c18197d601467987329da5427f4ed39f8c0ae135816d833957767589ca207614787dbc196656f92596012b9bb10c3663d7884fb7c5f83aba9376f91422997c52f4793089de5d05f48e73e04990db0b254f9c22ee1dc394a2343a86fdaf3d3a2fc96acdaee0868c522468ca1f9a9264e22240b5472cf29bcd44be85f0e8374a790a490b2bbb1977bce837a1992a5bae780ba1d0ca758118969abf60985e277c691232d120f2e169d95b012f3a9a251d1f2334e07cf12e1fa495e2ae21510d5c8ba5777758c898aead67e229a242ecd40a7
                    else
                      0xe24bb39e3d9d6c4cf87292388844d644bc35f2b6df577c78f17aa33f8bd9f25228815a96da4af9db2b18beb0ac235af8899392c3788a116c63ed8b5d2a827785ebc54f700f5772e4aa97627e760468124e8fc19a003b6f8f4b3845d8f8b6db0716acbaed951adb65728a3ecee9435a1d897a0032e11dd33bf029824264d4d22c6e35954e094526b2f68e652995ac8e8ece9d50bfb916f3b9e9595da5cf3c56bca0f4e7bdda4da3992e98f3c414d911126ed075b6096ef960db215354e34b3ab4d8d75d343e168f228c4a74e9c73820993b7a5d90e99db6f7c863806b09ed6d0cb62a63af0c0650c6751449d049
                  else
                    if c < 3 then
                      0xaf181851fde6f250040a6ca3d787afdc759329c73813340c22bb082d2b1395bef4f1b8c78446dedfb38315e2ee59aec316f69d9499b33a2714649e56459117d7200d7825428c9e5388f1f580aeed4827229a059a0c9a7b1ce34958064f9e54cee58d9f7f34e3743817a6a5d8e775f39b30500e73b63b6ac12e5ea8465342b3131ceae0291970c790b75aa403253481925b82a934245c7a1b8da4f139ee81ec22e1e6e38e7b24296d845997a11422917a69e9d21840499e900693c3aca6bc9c0ecf4885bcf3aa05ba4a6e7e747b86c9069bbc8a5461602baec60a1d94f71e4eb79b849d225710ed660eb2bc60d6
                    else
                      0xa5e0f9ec23725f662e16bf092e6e24d4a79399cbf4269051720a2d6735b15e0af34710efdf2c155ca977897d8671562fc39305417b71be405c3691b831914342932e48ec1bcb31665806955ace91805572237c948d613160610039282c55e2e3016e5044b375c415b59f5977d102d88d6d1f21ad4ce1349acd7c87d880fa2bb4b7597cd84c5e4d6d85a8ae6b73eba313c0ca66d935dabdb9c48d9b59a2c371b38bfbe3128daeb9ec99ab10f203d942187695c83014e944540b47138d042a529cb45d5c81829c1a0ac58c828cad415b68239a604bc42270d12b748f02b63772de5a600069c86e1ee56d081a3c90
            else
              if b < 9 then
                if c < 1 then
                  0x8e69e764649e5a089c86fe56ef1da40f0d5be5cc5ceae326982b0fb745cae5b0fa70d68a6ab95ce8b13929e59eeb754b56f36cd239f101586c4b144a1b590a07ccba82360c59dca022f533711139484c4e24d1494ed6246a9659a876101525b11909669e63745290950d244dedde2f409451922b4788d8f5c96b97945d5eb880a1d0591a50e02985c40cc828c72f504d18ea9a9d8c759d592101f752c9b176bed5c8917b44d94e7c3313dcbeef20711f0a5fb67945bab366f924605d2b70061306af1fef68f8806b9cbef4d0b5f696e3bb4ec86d441a9cf8b99534c20b4f71643c297b8d318658800a57f0b54f
                else
                  if c < 2 then
                    0xc40925a051fa06de08ce47fa965f0f431633396b54dba83b00108a4a4ad3c309715d2014d409225cd0742f7c6818dbf01b6af832c167b1cea95510b143c5cda4d45c04a32d6b025474c74ab20ba0d3c5f9bee1e9339058332e9e6a9cf16cf6a69138a781b5cb3f391aa97f23d2a96b9fbc393b7aca011193361dd5af5e70d1608c65bd779293f2b77d540bcc000db2e4b4a6ac98c09b85f3b09108ed748626a906adaa143a3f5a9625792121b49e5c46ee7915fb6074af0dd7c1f25ce947204ed43393920f12687c875ce24c91896074e22bd16d83726d987d73992116a66ecf1a933777ed9a6c38f3299ac085
                  else
                    0xbc700b5a304652bc512908e629a48b743621649023936ed9377108060b096075a218c5a60675d6f169bb79b74bb2c32474abeac890049b46b5a0414b54f8b984a93ac3bb9a521b25a45cd995556a8208d5e5a579cfa60c2fb1e75676af73c3474765330d7ae4d6ef2b1afb101ea5c5e91805a4e6519927489b2dafe5f7c43a854eab60da5924ca5d89b45b360c9a02822edaf798a15bd5945e033eb5a48088d13f30423ee0dbb9c689c60530b440edfc131b32c78c4b69c55e43a4e404e8b122a0d449e780e8613132b9402bd1ab8309d03a9fb0c8a910f2585bdad97f0502670f1f5b2476db9327c8c302606a
              else
                if b < 10 then
                  if c < 1 then
                    0x2f891f8af342420056b2a7a884ad071acce1c956b1659042e780b29b6f1781b6dfad8eb0a29c63dd5ecc1cdba4c2f2d1be035c0a81799d46f7b331543c5583868c8c1eb8568062ee1582423613dc6aec6dd07aa5e2e134ef1c9e56f33bd71e02f1d73204a5c82dd6974c8163b83ddb4dd544a33606de7f0a05860ef27e5be8d780ec60c84e5999c811acc1f4cd09a78a195301d5f51ea21bcbcf5cee12dc458a9324ab21d7b726775cdadac2598a0aa4a71b051a4eed7763c374b3999b579947ee422287acad7ef9a05eb564b73e23308669d3828a35a216bc32db5b145b308757a5f19045bab9af87b260a8ba
                  else
                    0xd0f83a8991756b79f5cef9b36e1738b769dab9653578d07612e42141a3d34967c951f9b1b161e134799e2b189fbc9a041192aa91a2a5a6e05752f7ec6967751a5662c1bb05f0c461e51860a8cb4a0dddb178f6f547ac49da9d84e63ad42b0d10d55dd7f298c590f5c004251dc9c1421ef92975008be4432848506e0dac4e19de6b6f855cef89337dcc2ac7b977cb848d43b31ca42b19715e0dd3242124138d0e50421e63820d99df00f5e286ee06834a6e9c5600b1b42ec31a05a6b31f9f8e7191e16b226a228cfd1e45c116e212f36a2c9310502fb0466b60c9d21180493790cbb8af0bf21b3686894732c2ed
                else
                  0xcccacae961b49001a3da9cdf59b091eb1b17ec693a25e9c4446d236f8101c73e5ea00b053f9a4ccb797ceb3679cc182392f0ba87976c6a58dac169b8d959b8d595072eedfbd05b0aa02217600f2e8ab35c317a75544e8ae2a82c00af0b2c9189817e230e3d5bcee53c4c42e41d45494eb73573812246ca00c4df32d64c7b2610e59231e62597354af8cc6d6e18adc41dbae877e6beee49d2ea5f2731866a7a9e8d3932fc17c33037554f29893dd98ec34c16103769a753310c68168b7104ecb9cc5252cb14d90cd8492262ed86f45f298183c32822ed2be0a9d64fbb03bae42a430f3b36114f060e0a7616ebfa
    else
      if a < 15 then
        if b < 5 then
          if b < 2 then
            if b < 1 then
              if c < 5 then
                if c < 2 then
                  if c < 1 then
                    0x88e355b2149e60b6dd027911c0adbb8876e510689fde8798e72bb810537c3ba855725bb546d3892c82591a6d124845f89a0e8bb047f09530a53b308d3062e741624428817cc0de1158556a34a635e33819bb691ec5ad6835a504d9cd4b204698098e81e7725c020e45dad8d7b89993480af3c1e26ef3ac6baeeb3441d20b1a37a537b8dba427788cfb6a623470908c9df1ed1739e79ad8db053ef6f5b2e51eb1d8ec9718c714b092f1e14e3c898ca840236390b8154a93b2e1904a55ce182251ca0b8d470ebc0a5ee3d2b1a3432d5c3ec041e2f4f6853344dd34c839dae9a97d9b94775231a18c77358a9e93ee
                  else
                    0x6e5e1312e1f5e6b8587326909d3a0415f336bb0ea6b8e078c2e926413d9507720a5cd47895b4f141b18f3053c768863573a55d373ecc9c11ae75a0e16c435a0f295aa9396f66415a9830aa71b4babe081f0c19c4eaeb37a32e957c383a67876d58a235e21eec26eac65f81cb02466b5487cb929ba89711f70acf319507268c87bb82d28654aded74716b75a2bc01ec8ec1c18b0ba4484f37c67f4d447a85152932363ece07535886358d901267e9b82c9c2a551d0e587bd5ab63e42230a6fc246d43942729c0123cb1d804f0bc43e70c24f087a0f83b3dcbd6d20f332a1a2530db6fbb027c08036a098b63311c
                else
                  if c < 3 then
                    0x92464622906715ec6d10348f1f715b037341517da808b5ef3ab6f59623eba341194c82d514f15bd29341be106db707bc8a9e962652d53184deec0ac1662d832862969ac77ba1720032de6950fd1a972f10ed6b2fbe881dea3164a2204098cb223d7c2499a98d85de237a4d6ac041cf2b0bc295142cc58c357dd5e185272fabb9bc6d8515e9b0b0dcfeeeaef337322edfdbb862d20cf0d87975970223142e29cf242bd332b5266e5f33b707dee39711229f65d45eb39522194388e4869bebcc4e7675a68a8a19f257b089e01d6472ad812d69b8a6ceb940431c4f3aed1e6d92f1cb3c7c6a5167ee033357083d22
                  else
                    if c < 4 then
                      0xccb7902d0bbc8db41a7528c2163ba694649fb726042b124c531420e2b39a28a71512c625ae2be977a605cf9f3004b46cc153c0089b4d8f72b37d5ab11b6553a71de6a1dcbc3851cec1c0d9cb16c009b9621e8a982c946d1fa38e328a582e5965673a52db269676d03ca123e36f766b75a023b0466c12a14889a775cf274780b8195891e50883a5dd5530db31191005a15960b43ed69c16285faa48c507879fc4c891163c9b3cc70684b1027d9aa499987a9f3d82a4e265d5ee44259d403315909f8b780962d93b8ea59317f67959f61e5d6822272b789da1838cb5bdd476c2b4e22c7039062e1f8fbd804b8c52
                    else
                      0xb62514b007b8d1c7f95f5a59129cad0744d8215b338e170f0077453746dee5cf38554921bace54594ba7d64bf2549c1b854415eb73619e2df3032737b05ae0210e720d08898763272cd8e1f00a1bce2821cac7731a6b4865dd889c74d3d8a3f82689c3711a0a2b0ef6105f1d798234ab7ead818c8c8ba2ef867e06b151d978470b8c29c2e60c5ff0198ce37528a89c1c9bc8cfb521c39430b73f7714d3395f841262f16b97141e48177872be49d5f00c6f8622943ed6b01140ac749a21f00969d3b52c1eec3ac3785715e1945596f566ab0c4a8dbb55a20ec015c6202d44886e80b77ba1c786cf612139edc0af
              else
                if c < 7 then
                  if c < 6 then
                    0xd463f66b7cc04a32dd2f5bc9ca272a8d7b89c75aec56662036328e097574cd05077c2aa3b3c4cab8791067bed80627885859a25c490af22b1d1e4eedac1a9b5d96214b15abed4a32624ed01f37cb7a7512d53d12a0561184ef347ca76124cae77164a9b1cbb5a38e3bda5227d29cefaaed0ab309cb62b45908b2bbd64a1a5eac7011f9eb2244217c66aa853868c51c9f5a853838a6b5b9d77cd9956a3e01706ae033324e3594e0c3e4d0f45150a96ba299249c58c394771d01d0ac2463e0f15065dbd01084acadf1b066560996728d5e41bb112513d9b299bcf6f0dad48ac0bc9e3d3488613241bbc0cd24aa0a
                  else
                    0xdc7e2334e0fbe522275b904ee20d2351da592dc2cc8ad4593ea25d6caa0d6a66002f7c190097ad1328cdacbbebacd14e1e34e97d134e817ec0484f1e98288ddb8b2f797e261aa00caf7a53553edac813c307338dbe60ca8921eaf08ebbbc51ecf2ba0491f2d76c9b83b6e8fa656dcd278dbb0a8432e2dbd0a8606245a2da49083917580696c4147faa427d0c0f5efecb14eaa00a2a2eb5d2de369f182cbc044afd0506e8c24c27ed410a72e5e9d498c12fd9bc370cc299500874a58bce6eeea16b1e445ef167d4b3d7953a876add6f2c6ac90f8b97c20c2ec72285e0f20316cddc2a9b048e0654ba48ca28d3ce
                else
                  if c < 8 then
                    0x5eeaf7e824c77f9b14a919fb4ec85358c2175da0151e03606b14207d6ef4b233d59c0d9cde3ad6b774e9330092573e698f0b32b3b8a6b8a335e24e07d646a0cd91717df703b787d073ae89aace81b867efc49e7c9c58c4af656cccb4a96da51c858f3aa3a4870d8545a90303a9270226ff0f59a83ae5fb82ad71880af329884647b1cf3c453d62d0ec57962406c7a8a11f4d939c3327cbab33a85165401b8c9931c90121195d2cd9cd8b20b34e81b58166339d4629bdcf551db9c26ee08bc0e5872e227f43e0aae5009f4c4f0fc651bc425991d8041508f66db0564d76082f81939e700ea7bccac84ca63db17c
                  else
                    if c < 9 then
                      0xeee32b3476a47785d6641b01549aad2194a6248acb0f6184b29053d02c8213bdcbb5fb03bc63a37b2ef2916b974c474e82240d863482e3088055051408e9a1b1aca0b855eebaa856ab51b61f79322423f61bb0a81851015c4cfb2d4319252e3785198adb209f54f49715f2d10887da042276261adbd5a7628f557271b10af004893548d9e8b7b5177cab344b07bcde2eaa45903817f0c5212c79186a7d6793b4ba0e7036d3cd662aae86d718e736350bf95750bc5a0e80958a9f613dd4b7bb5fd363fc8076341db3d785e6290e21df3c9051133ae309bcb013aa058bb8c0941443c4e51629cc700b242b90b0d6
                    else
                      0xe2f7797601860e0b9209bbc3737556813d12c44e0e8bbd195ed1b7494c51796e0336d2c46d1d32140de1cda07c05899ee100438f00f5ea64b0a7be3a6095b3d07ad411c06d4642c520946e8cc2de1c90c0790456a865545ebe32171be9cf8e727f8c60209a9c60bb0d53b0e979b690f158c275992c5e9a8f5aaadf5b9897554b4da2078a53b97b904f00898373c5a80e3243d19e4546c0d52eb1a0ad21ae633ebc6d5510253a6c5a6b59c38f19a1769d05048d4abbad5a28a00993617c05641b71789e95aa5f0b9e5a8aee9c8da45a3e54069f56b6629d147e0c056f2ab6d39a2d468105f21a445237826e8a84
            else
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x10d106f1c1d8a7bb5a4e9d02e46a7a4a58e0777d2d1aa5743e1d730a2a96363a51d536d98387977582db38a9f7e18b1b5c7a129088f24b73ca3b66cd95b64fd54273c8275c1753e35a25fbc9636f99d9c865f9d1492e578505901ef121611b7c433b0594a86ff1eeed488175755ec206c07a3b64631416715f88256159b87241c77773d06064d8b8d531689303d6649c4f34dea31c0c6017ad82c40c5d220d4c774b474b6e6d1a5a526786dae1c9d10654927ac67b5eb101f1384d70f30749dc4104087b6ba835301c1687296d0631448d360d32593b4c13f2f5677ad107bc27f14fa20e15d8ef94fb22d3c9a6
                  else
                    0x68bd6db094cf16d6af66aa6e723d4af1e3a6233ec2d6fe2e38b29cb57e84cf899a58a5124ec0bcab39676382b868571caea5d5491f33ee3202c6cb893c55b1632cdf0deaa70f6b243626911db7473cdd57d30c4c695c85d5ee52b100b91f48001a566960439184824a048a91d9e4001ba43511781aeb48057290fcad06860346fc92e5ed15686fad796a3b74b12953a26607c9a68e9011370fdf0dabda1e1a044d4db9499832913c77aa4be891cea80c692933ad0851dbcc00016aae6d63ce80cf93b8e550b0a760253947d0eaba272c44f503c930c4d979b87add39b3a937b719c0ad79189131d66d1244e50d
                else
                  if c < 3 then
                    0xf2ad3597bce1075a97cce8e4ea4d0f93c2282edd212b59a39d2ae4412cf37d39b0af17f579e9605db387b8c0279d5bf0e5884f2056586d64323e72e1cdfbc39540cb3eeb414d2670ca608267025fb9848acbb9efe0ab925cfedd7ef29a71ea606fb3e81afad6e03aeada5cc6d7730ed5678411d3fcc2adb9978b9739127b60beee8199f9a0a2ec3e4545b0605a47cdce1147ca836d51d86e9735dc95b082cf59a2ddc45153eb713be132f29e188783734815209279c992d76305788e4fe1a353d87447ed26e687612ae45c1e8894fa2f39342b69b9b35b533ee71b8cb922cee4367751c9860ee8916251f20644
                  else
                    0x6837fc8bb2e6a402090ad416e9e14aca0c2026e2b41f7a77c01990a296ca7e900f65e3afb04bc3c0ac98afccd53a858a55b3b2311f1be0a0764eb991c8d331c15408baa6e1c84477ebcd2eb21c4be68d3138aa358d17007b6491950715943e15a26b5c793306c14dceba94a0be08a99098322d8341565681e2a08c16948d43033b5a6725ca66f9c71cceeaea4b3527aeef1030626184b1e1260db1ea2c596256595812280e5628caf37ea10cc44836711677bdd9eeed99707e2a3fc4b74a6b8e6f3b753baf26066df8e57663a95ed61ec1f2a8ce4a123ade474caa55b882996455c264c066e197847c0f629ea5
              else
                if c < 6 then
                  if c < 5 then
                    0x209d2d636d3923009eb92e9b8ad982aa829ac0435b575acc292cdd389e1d358d59a9a83c7412ae5ee31290236549bbacbded7b16f9673ed68e1f0d2c9e779568e1b2eccf1a2f41cee00e0a4cbd049ebd2a60f711000a35c9ba35e143c75a8b5aa735af763c7c3b620c051951001f15e465cf946bec97b06c8c508f5f126c1873ad0d93d28601c839237686a500cb041a6137a049632d79528ca7c243dbcb40f0ee5a5da214c38da29e059d33496ec08cd2394e53adb10291c8bcb8225811cd354675c70bb7457c2be94f41adb872380046a92851038e0a309e1ef511e136db94340205b5de2988812cc0880a55
                  else
                    0x41b430487300ab45dd1d33b6df93a35db0f17c5cec97cef42778b2dc31ca03a0de9a1d11224da3755e0328d96a8f02aee089a1e6bdc223b2ccf0a97345ce169520c339f7324d739b49f223bc6d7b9c762457531fbea032c8050ab87991bcbbc251126e70ef1f8b1d1b25175a5892ee9abb094cab41391c6482601f2137e8e32d2931907cdf1906349904cb285bc2807913a5ed258bca6931fcdd1f37c6432550491758c39f59b52b5508b33666e84ef2dbde7f09b242f3901e5f8b8c2395fd9c5e0d64eb85a12902e58c5981927db3264d81f3504a5257212198e81b7b32d8195bb396a419aed5081ed9dd0b81
                else
                  if c < 7 then
                    0x8f269c5c4891e6c19b955a8c0de297e14a269b4784e9751c89b4285b32f87c0aa2aa03ca344216ca53b02fbe2d2bb6df9ce575d6355241b44c517302757e01130beca00ad89f64ce063649f28de89b8f2f69ca2e60fc46b454c37003fbe31b8edadf1cf18236422b1bd927170348b74e47fbe5775aec75d0cf845355f50a170c513e3ef726250f7c9c4c1295996df5f851a4f591d75ec3709e218bd1b8c1ab0e3820d4d68839a347b505ef91399664bc50e564e2dc051d2623f203b72f25d18556d4a0c559dbbe3e91d73532f1f0f4057e1ae2a3586c396a7acd3bdd14e0b7469d8a2e263d5d15d3343665c93a
                  else
                    if c < 8 then
                      0xb4d6f241e2b20a17c1c1399f4e44a6c56354345eae5cbcd84417aa2d328e6bc4ec0d3c463625b3e325ce2cdef6334213bd11045770351f878f9aa008a943979e58258e5c3ba5b68886434069d401765c071c67ba4f90b3b0b26ec0895e8947d0227117c483703dcc504d8bd5851c6b66e5faf0654717267984098f47c72cf337c6bec4878a46cb96b7a1683efcc54a89f08b512889b64b7118bebab60922d23fbf308676fa10699c84e091217a45288194b7749fcf5b374e93bb2f6df7708ded464aef84e57ab75a8d0b90db6f95e2972c75a172facd16a47018f5c57e52cec02e2ca888cab4579010e361ac1e
                    else
                      0x6149483588342141d5161912abcd62f07ac683902a8e339ee6d72bb31bf7bb3df3400a43046541190a8a4b4c1cdc36ac9317701d0a218d62522939222cae5418fd6a68a0438671e9ee01aff048104f1cbc3201d06bc6211581295efb30438e866c7e94e7cac5b19eb4a6b95435e95ef31ba197c82e8ca9b4a8f8951884105db6d07d98ed646e77d661d6535049005cb15117743fab54524b356b859f57b01e1762d4a0e273e5c2356ef245ca05ed6b5bd9d04abad7651d6b403c95c0687b4570c104f9974ee67f9f128df5a3cebdc14112aa37ab43bebca065fac622e401e7c961adec02dca2afd54473bcd149
          else
            if b < 3 then
              if c < 4 then
                if c < 2 then
                  if c < 1 then
                    0x58c2e33ca15b7cfe31489ca9163906957cd10543f3570299d0d4759db7c68d079b6a39b5e07ef2d47e057c12fcbd9caa0e95b6c38524c461b04300b0da5a33b0b7ee6e97f93dbca600620c9d320a64a60811847b1255f6a98bae73052d1541cd4b4c334948475ef038e290a10084493a99244a67ae9bcc486d2b476ce7e09083225398e7b0902bd1bc77645a117587036f5628982dd96c603bed66b29cc4748e40d48d610e1699d17f025dd180f3348de147bc1a9cdcee5765001a3e8ecaf5a2676f195470b3d497d3318b33e2378119d12d1340d9d8b95898959e0072680d5c2fc71566d1422602f0d5c2072f
                  else
                    0x310063b176f9912063c15e4b142676c17d0b3dfb9c87623642a8a585cd3506db664dd4db899d67545e728ef05e6cca28da514de9e26176ba4770156ac488324ea05f86d9fa30cb4fea705b6b750994f9dc9a54acc3957217121e4558d400bbbc5a2eca8e14dbed59765eeeac2ad083187cdcb2fc24462e17ed8818417097e01c6826e43bbdb94137a20a6b0957ab2106d8e2f34ab2199ae23c07166d39308442db8f8572376c32f07dbce346f6b76ac069893b66bcf78b9531ed9f1a387fa8ddc3328cd3863a530c246d22e35cabaaeb11a6073cc76dca0d428b07039af13435c56f2eeb95cd72577cc76265c9
                else
                  if c < 3 then
                    0x5b8e0d4e1d14862dbcad330b5479f98e39f2803107ba91e2815800967bb21cf3fb2275b2f0e41763b0f83a81f3a4607902296be552cca502ab57b86a7e71cadf7dbb76db67dfa516144bae9458cb9ab35f71965093ae0a2f87801092de7b1e966f834c8f15b92405f11d567858c25d105ce1de87ea733de02e1369ef1184e8ba62e3c94e0d698c4aaa5c7e21f68b6b60d6aa7415a6766599f904652fb0d9267769a34d82cfb05993b3182bdee80ad33143dba4557691cc1979f9c0a7eff2925d005d95e1990356e96d9eb187eb232f984e8764838a70bc99063b995606d4f00975e504d7cad051b33d482f8125
                  else
                    0x28d70a1511d92af0c326e0356e2debb04e8b13c7c70f96e96d799154c2529819e0041c95f30f1b6b545fa80b6ddc039d34fe4540381552dcf9a4219f2cbac131307a94f891cf51f52e90a96505d4bf2b8db269e828ac989f88c9bea4d822ebf68df6170dc99de16e6d615063782e9f444c1a24350f66e6d4ea5ce49e25a6e8aa78b0597a5d7ddd7cd4a41e05000d93d3ce39a12038af3b88bb29341d172dc801f0f2ec7c51d2439a80c8bc94a7ca1205cf46566e7d3c4a148df41b7be994aad5a3a47ba5e543db82a82aef270d2d806a2b2fe24a435b85884529f2ec24ccadddc8558061d12072850e159b9add
              else
                if c < 6 then
                  if c < 5 then
                    0x6ca9df4951f4c808fbcf7eaf25960139046fd5c7fbb083d89d01b7b0b7557a18124b9c4198a4129a2bf94521112461ad4b03c1808a5deb1cefe8423a5459646dd222e1fe16e258b1a7a2532c2babda5f32b2b312a5e2e66737f716f9fa20139f65e6f47e2e6a7b28a18c392f8dc59215a05bf151aecf1794815eab8117a5385503541be5133c266285221231aff37955e98c930a1cb15caee5edcaf12c249ccd0c28159efca87ce1b8b643533a3c3966214d354254218d7479f1e69436dfb0041243f246b91ad5484f15ed1438443b7df8062dd651210b05697ef62c5efa9872ea596135e57b29b257f32db144
                  else
                    0x3f573349737c4cf44f263b10f3432fc4aa303937d955cd8884738115d98c29fd4443c2d3e76e5775e211bf55e673631b10e3636d7eefad11b6859556e12b399e4eb87f552b39f403d84163f35a3c504728b534eb55278f5e38d25eb9a824df2484be00d127a78a32e90bbcce14f48e82d648663e68ba50845ce6a9a8b0f878b432c58ae9a74701503a4fc2d5b0816cc2a67e73230906066cc8093bb1dd301b4de4625f4231777d26c975b43f40b55a63787caaab64c7f2ad7d82993e5810e0c12a193a7abdb9638ca7529e55de501d4b9c1e4ee6cada2e0315f00928ee69041cb19fae4a2df4391293864e7dea
                else
                  if c < 7 then
                    0xba46575b505bb38def629bf6625f2d4ce29759ece4898819705ee0cd9d61bef14a451415de2cccd20521b2934f7c23010d3194e747e6042dd2d60503d6b54e538a66c2cba8a768e919bf2b4d2c6252cab2149db74956122217047d3ab73179f58c620345c3b6a337511c558f4378e2cf964a2cb97840d46c12f9eb9f769302872d0588e93aae37ac64f7ac39c8d75e718dbbbc1e67de865b69d03a688492e1d9b8ebad2294410b34c68752b229ec295ebcd56cb922e55a5c94b70deb75a2816d2b65dac64d84ddaf1ac7a4584a9596765532b2118d4e8cba961a1c3ca287ecb1ba2673008565431cd56083c5c7
                  else
                    0x731234e81c1cede29f6cd9faeba3eb793cba8cff0d5f3917ce93a9ce30c21f7e4a00c9e486bb3475ab3bea268273b940c0d920b3a3ee1b4599537859a45bef3b666a4027dd4fb558bb0f25308713e761c302dbb2359e24c0ed6354bd43419d9cdf39eb679b578c9b84d42f0994364d134825e728b7d65cd4b7a8bc1d49007a7cb3ca4a7b62469a8b0598ea73c886fa51c908f66c0b61f2585ba1c779e7a7d4d1aa634fcd0fa718cd87832263805272a369c4853bda0aa2bd248b3dbbd0ed3c577d3801a4b0d26b8dd9a577a408f88b213b9fb02ddda87daec921195f22bcde88a97b00119642298ab6f5e90267
            else
              if b < 4 then
                if c < 3 then
                  if c < 1 then
                    0xce5ba8b77845edb847c01f7a994b6866e892a4cb26ecd6b1d1c347b83698b3c29dd18c0601ea32c9c370e87538a209e264dd8dcf2f1524e1cf39141ae5da6a3ba345cf35d038599003ec18a78dcb0d54869942590866d06eceb03226f8aa2d4aae6ef0cc234419dd959eeafcba56a5cf62e046bc9731d77a9fe265adcd939d127abc9fca8a66c7fb3c511cf0925a3a91b5e995739209e6e6d4e4c2c62f49f707757016cdd338e6b5b17aa80da6a5e6acf319573823df535b860b924e588c732d52ee693791de1876e684bb6c246f2af9705cf769baea125a03a8e99760beda902537bf025f34bb607d1d13951
                  else
                    if c < 2 then
                      0x180ca7b48c217c9b9f085c97575d30187e3b58ada626354e71ca175ca2e698d7432f3e4962c64191b7e579e69e0efc1ea1feca749a09c7259aa93ebaf2ce02ec02d0e7bade142403764698c93d1a8820915dc4ee90be1acc03cdc28253f36c93352a5f6c54584cc990aa0bd2e05e6b9ec32f12e16c30a8d6b10b6c635ce697105429e0284bc1f08c817561adc096fd1acdfb58d072c490021fa705483f63d994e79ce4b713b88da77f4dbcb84e2aefc637e2f5e13440f130a10a038bc9004ef73d51ef7987c41447bba03dc7dac2c9b96006321765eaa854a690b3b62dba34158ccf8b9f29ec714ec10a0fc78a
                    else
                      0xaa8769f236c02ef1d15e1853e69dc6d5bc9da2aa0a2d2585f081a1e8690390ba07822b9cc615d44355e346181227b8dc7c1e5809055bd9b84dbb2b5db9365fd504c09c025f50f52d3a04319ac5980d7961e6e0d57527819ceb0949a0df4ee244d4d815b61128f05af9608bad5fad2d323a1ff2c7dfae2ce926370ea020c11b59184e57e9413545534dbbb3bbd5045c2271343cae81f884455d8620e79caa40b54db402d68429af1e53b1024977c125d3a2693426ac25ca6ee3a9ca06ea798d0fb180f455ded4b284fa2812ce71b4810dd61fc50e25a2308cdc91afae306bc702c562fc9c329b75b54173094c54
                else
                  if c < 5 then
                    if c < 4 then
                      0x3d883c8d57f8a1be43c0b4ad3ce9b50227c53ab9de56ac49d203c805e422bb0a118d55afeda8fc34e894c00d8ceec098ef28b21d936bad1416a4f41371119804008a344125b0e615296005b2e899b6da1962761d996dbb91bb961fc39e8dfcea45dc1157ac19ce774394c1b79e228337941408d393b5678c2197e1ae1aa2d2fd69b4a43728469fcb21205e10309bc218e485f130015cc8dd716af3121cbbbacd9627bc5865638c632674d878f727e2957a58d609d9cc3c370cc5d0914e86308e39fb659c3510367d4e1d1d0d950aa6a0fcf58f5c6dd0bae64c75699aaa2c36a9087b3542a8b7a00c1cc9168660
                    else
                      0x40e35ee302b23eb866a44b78233a29d7475f79b9de5e57192fa0668180f675af0bd301d4687a8b0c4ed106c44c003924b467144a78e462e518a5331f4c6daf9f78b7c895327ab8a08d28cdbf5c23291440a9e4813f8663b5850c571cfad937fbba5ac52c2405852b39b6bcf388f48f7a04412fca098afeed1f9527b5dec916e751ee32da99a48a6b09a4aebc42f00183eb81680c04ca2d31137514e57dc966c0bdf3203f062d27faa774623ec32888e6a4f01b7469c5fb3a0ae78440f040f1404789db4c4a0381a2282c3384b3a371af3649d80c904c02285b81e1e942c86bc06217c8a38f73085e3bb290a336
                  else
                    if c < 6 then
                      0x9b70b203636749945b4739a329d9f1bf99e75970f1e27264f04314e86de1e4d526c11f00196a663d4c44f05885d2f79a7dd788b5b8f9d45aa3c9c000d1a3027eb3ac13cdadec95b7cef59e9b4cf5741c52ada5d05bbab64d932a5f9afa114d96590b8bb0f6a96a7c82e6994cb1ed6848a2deb7ccb0c935e2e44b95bd28e11e3cdbcdaea44d535ea43682ba5479bb811a269b78224b3401aad8723b36736783972477d829aadc3ca3c74ebb7d3e344d401ca276d6404ec877bd9508237119428b543eef7e108834505b7d399c5b199b9d803ba29e58be781887401c2d396864b3cd0b7810263e0b12770edcc215
                    else
                      0xb2560802525c368d18a48378757644529d2cb1b75b36d9ac89c36f6bb4a1c9640b36871536da499f6ea2e36f075c2828d8b70cc45a2c0057853fc77a2729600575d9db3f12af4481051538254928009e362160c555f85bce7a200de03939e438b786521d460c8727b4b6b2d34e414f7e34646c24f8548ba899dc79b63424c7b09c68a3ab9afbec18f967e5989889147559f698e3c676d093dcba8848d8e4b830b762d3c69a4802751705de9c670bf0b0ec3c070c8e3236ad2187a5981108f7867c8aa21577f78b3b210c534c04d21f75ab8bae0339806ba1c43dd4871505ab7ee2108a65f3b662acd97086195d
              else
                if c < 3 then
                  if c < 1 then
                    0xc96c6d68ddb3bdb82b94daa02b2d00cf32aa10978dbe8d2f9460ab7a115e4c8a1ccab15d85529ce3618730c08e20a73a7b716a46b2476e81bb0b7db882688c20138d6e3db8f3a793494266f19c0ac1c90fadacdd84f42e947a757c3b696c34a3cf31b70509a26d02f746b75e3d75d2cae264604dcaaa4dcb2031392558fb2a77ab5a07ed7b38216c80c71a93949f3a30906c676d25eae998a377055a9a0a240d7c9346de8f6e8be55a105c0e18326781d07b358683b9b9d07f268a9baad4bf181360717c4b07cb7417b9d5519f7d050823660521a849e6410b132b4efc79656bc2025ed9d832ca96f58c968e50
                  else
                    if c < 2 then
                      0x705cc5bafaef578a398b19cf45b6e12f6a5906f0179af0ed433501c8b3860f39bcbeceb92673e0bbb892d1f5f861e4df350e17310836d52ceebe89e7e9e150342743ef69212f87582498665fa3e2d0427b20d2495148ecc0bcd1c2882726796dafbd155533f919007b922d2151506fa96be4b50c0fe381a348a400c2fb019344b47518b5271ae2ad72b3296b1f9ab0e3d65115c33746d92c84f054ba4c53e90a5203e9deccc789b3c5ee66d7b133de79303c2c5e72f012ab64ece7bae8020b4662d2486d6891499786912654f2e0abac79e1b144c801190891124faf49e1a21a7a81b253a2719fe4f95da80a48
                    else
                      0xeddb4f829ac62aba61ba0de2f32a4278da812df76fcc7401c280a5a9026dbb1329b903102e0dfc0925c5b9329062549021778c3ed78c1d9f19223c20d1e6786363c80e426f60382f1c39059eba0e6783b08d66f0d752b8a56d48b85329a61975ee014842566261201ec53dddb5137be88beb22f293606a9aee520e104688221b6e1b1bcf253e0b0b836fe751109e01a6d79bee919495dc7d87d331d93d2669cae0260a5f2c3bc84bdb6d1a901ea8931858ac5b62173c457322accbbbb5b48545736358ba3201442806c8cc9a1c2e7477135c017cc3b4665e8ad6d7eb570797774383971c5f379e058d6d607a30
                else
                  if c < 4 then
                    0xe989991e339a6ce7c327928e31f465ce69dd26a150352283a8b517b31758c8b1ebbd025c203cc45bc3f4c2b38ba0ae836b1b3abe04986aa7e53f37d7c4e7b1f04641b9f245c859afda1a0b4661267c4542dc5315793aaf9e315ebcb3568da488cb4c95b56ae1964558e8d5c0c8b5e967635965f8aa59ca280c3a0a16816a5c1d14ee0b1733846200b263b011ed7b9ceae1e0288610b667ce18b13845f11807c1d1a256c5ee26925c9664327dc2ab7583a9eca68a24f95c1b04a9bcc76146d58ee26b04bed9846d97e78596ba3d6bcf9a942d1eb69e46488271d835206625453c2e60ad43e4969d00b18edfa87a
                  else
                    if c < 5 then
                      0xca7bb6353874dfb000af6b8ea61ed11c59b47f23f9b0b1e318333979e56b99cd971ac1ed283226a74345bb51b6c5e558e738541252cd6a5bc256bcaace5bd9bed500b48b39221a5b30750f91e887ba81d9dae4c78dfdb34b501ea4c354603be454a9dee205f3b67741acf7f4783d7059f25579f08c3cc70b2e4657b3cc0c5bbe38131d5b80bef811e24e3602fb0b469b3eb199b7ba1eb39780c75815153915b6b7e23ad6484cfb756e98188f6609e121a8cd5022b2f0ae5b1474895e7a26e2c2b0ea3ce2d42813a2826f1d6517ac4ea29badb61a6425d01ed73386aeb9579a91ad0b48861c21141f9020dc2a16
                    else
                      0x64f7522bb4acf06ee3ead65fec8a81f37a61328731c9f5681383196d0b640508db09d2c8dee5c8192959b383d5ce30559c8e8f49be520412718ea8d1088232029cf6e32a13ae6d329d02d9ee180f22b7b4c231ca33b3e1cf718ec5a7786e036cb0bd5d26fc735c2012c6b5b7178e9dbb66c741ac121cbb46ee041951f577bb216fb5a42b6071a1eb8c1fca8756645850d431f9267529935d437db982710d056c7d46b7654e6516d3dc7443b45a04e8a621a77501de0c9409704809544d82691b7c63eebd792ac8835dde58ad345ef764ed21d45383705b5f18046d76bed4168ab7ed5c62e068b5adab646d655c
        else
          if b < 7 then
            if b < 6 then
              if c < 2 then
                if c < 1 then
                  0x68705c0599dfa3863b1017f2d43e8c22d843ee04da5ca7a59b5751552245b4da2cc794eb1559b99eb2d1eb4058633e82ca769d5317b93f67cdc6e75ad2581900ab50e58091e700ca75b57bb983a55d1a9a7998158ea3e7675f2a542252e05eafc4fbe084b84373852a89406d830815474c3659f5d69e1c04b6ca988404e4e9a96252ae351a97a2987b4232f8f134819f1bb0ba056a839039eb24c44fadb1c53792577f51035fc06a7888c48424a8d84620c9da08d00de0961a7b836373378522692e1a3b9de2ca40d2b8ac0410bd5a5c62b572bc16a6f3f9999c84941e46867a74120bbbf340e75f05e61c6483
                else
                  0x2248f071e554beed73b36b2672b203ca2e513b330045f26c6e729e6701b44d47c2e70a4e425579f09caa19e6e099bb20afca24edff106b5821cce7a9b6bf37757126a9a9e6a2cbb234517ba40d0f293742b1daf97de4c0b8d96f58014726cd2493c166c21e6273a697acfbe50caab72889762d7871eab74833a4ce830c2bbf26192916446633fcae52990e0c68bd778176b494bd31922cb42f2b24374ad2f57dc706a2b45d7841c8a105f120a6abd64834a64685b5ecf2085ba95c21b5dc4b196893527ee8606a5a7037a6f7f0dab24fa439ee7dd8c328936708447af274c41871dfb92f3ef43c935cc5086b20
              else
                if c < 3 then
                  0x6fbe0045b1fc52cea52b8ac61cb8611774a90b5e08d1106ebee060aa80777493549a9656946a5d5e1bbb9301f78628d66d6165a11c9f07792bc6fd878847294e39dba2358a258696cb93039d2a2fc33eb692116fbbaa95f2d2f12d46708ab5ad74a2dc08c48459dde8a2bacb436218123b555c8afa289517366b39aeeadc74762ec69cf0db2827e4c6176b25909ca538114c124ede95ed5230cbc087e15b113f9d8cba64e905513cc0ec847610d487635294d1dde14cd76b5b5b9468db200c2ab9094b324b77d54ba1d025082e6787ba9b3b649ba1356abcc471d0e77770ccf1c488e7ece4e0d49a15eb011d06
                else
                  if c < 4 then
                    0x1ba173135eb902d5918bce70969a52b2c9dcd637e60a56e18585f1d3bc8fc876d1c0b483cc9446a98394edf58d6e5d1a4ec9461f163431180e02ee936ec5696d0806aa286acb14c25df27200bad44dd113a3a531b4e7e303bd749849ae23826046fccc3835b24d46c3ad5786cfa781ba70062473bb6125fb951a9fcb15464fb3355918549173107025a673718151780f69cc0a674643642643866560f30e6f7194faa99737869d08c144b3a70dc2734d485df5a848750821067732a1c146a24414f899851488a2e7d80c9407c09558d53d72ee98e24330dc335c951d1206be2d3b3402fc874e27374e7183b463
                  else
                    0x93aeb03967c875a93bed5312e2d1bae3029aecddc53f24062d8392ea23693db1d3a39142ba914eb6624a9eb7df8af273a5aebb1bae00ab44282330c4301a270427c510c1c19a0b90a7236c4879690aeca2181d641612634cc586bb9191af387b7d2df40663ec680eb1a77509773a6c02425ab096145876a5049d8abca5fb3592cbc7162ba66c3ca230131aaac7a62a1a3cb80ad9ee9b00e0a889f3cac789a636eb2529d1da8606ef87cc099c99ea449f362a1a002ee0a3d39a1deca4424b37b55f9141ccc911ec8350568e3a8db0ed32ce4ca55ce1a53496af9908a75659b1809ac9bda67415cd36b79de9f08e
            else
              if c < 2 then
                if c < 1 then
                  0x31e788c831c46b98734b9deee4879952ee77650bd1876b0b868cb0c6a8f5402997ccc8af7d77ed41789432368f524854d3a62fca66b46177379ece43eaf8879ccc10520e14645c6519ad44105c52782a174cdd0a382421d27c955f3e4ee5c4ee288d04a55184526a116f4bdb252aab5400477920f912a102e6fbde60eea5edb05b410a471575e3a55f03488d134e72762c6337a67d5562d1893bb878cb48163a3a24ec1e0712c04ceef3ea949b5a45bc825ba45ae9d08924be883c7902c31967b676015bb5d32c509708b6f96033b78359a2551aa5a154c5cc2596d0c79e702509b1fef83a47a5c326e18f09ea
                else
                  0xc368f17a40eb92352708a9d096a09600cc01894c69e49147e552adbf392cd0410fc95eb7209da3ea6c06660ee31aead576799fdfa131b24641446569168eada22b4854b05c28eb6d4a7b7956c4e853910cf1a596c81ce26c900569171263b81db48b2f00ac68051ec0adebcd2573bc4e49d6a849f228b922e57b1b59fa0e55cbb690936392900545b9cd79d8b42cd2e58f2a202adc0b090d1adb425515e3a863bcd558782fb584ac62611c1d9606420b6088b855c9d1610c58371c0ed50ce09ebd59966b434226d35d0d52847d5cea2cea588e2061895a0b8ec9893df9f3165530e60d5c4208a98948baab8b1a
              else
                if c < 3 then
                  0xc22d2e4eb29b039cf7cfa3531964585f6d6627ce3690a69512eb72961b60d47b4a85820b9621ec6669b4a6044485c3e51e79ec2d66638b95274dead477344e4e275bc92e9bc602553a40c02c97b701e3c006cba4cfa66d0c5713131ea470f19db87937ea3a279adec1e6aee5e45a504f7b5ecc338eae13c13b01206eb2a24c88785b559feca387dbbeae9ba5dd2de7040ad66ea5231f3427e990fed39c27de0844e7aaa76ab0fc911f8cdb4f24588ae7e12b0c8bec066fd9bb1f0da605519e9446bdaf9dad9227342bed29afacc66a076bf03c9b422d562eb33446b9ce6fe65d99c91b0d088ae7b27c9adba057
                else
                  0x691d3c7cac3b89fc3077a13c1cc26fa17d60990e870aa018cc63180da651635bcaac2bb302cad8ed788d0b6498a52e27f245b08553e96b3e053fb3a9adf732b7cc2ce012c73c8f2985a3acc91aecc2e2a396ec8ce4b9ce328db571c7637845af083eacb3105bdb730deaad6c0b3619c2281005584e540eced50151df538cd6a1e66ac6b622e346d6892da1e7f624d80c967d79e6e3657ae35ee33ccd57ba96e31ccb069a038e45d18807f8b60cde1d9b9477b56d461d5c2fb6f5227d82b6e9c525daf647b9e00ae6fc8aace6c7a493c27d6d9e80d916fa352f803c58359f7845a1d4a5c179c2384293dc4e71d4
          else
            if b < 8 then
              if c < 1 then
                0xcda051dee25c02cb48180a658e539bd61b42710aae6b4a5b9bae8e8edbf7443f00a8a0f276c1d2103e6230ee99df0667edcc02b262d2d15c80f2e497b70dbc11766c476b7055d8049dfced6e31cf9d2a532e448645025ee00ad8538ec187491378d1b3776b9c74659a082cdf5d194ee4286b1f784d7206e7a2594fee112c69e12f6b74ace93969f3c7621398da7e62d059accd2f39075d7755e45cc5bec25fb9d9afd5c5cb329801cee2e70cfe1754b3643d3874981187db6debc741f0a97a6dd722dc2197183cf623099258b208d7a18155c080ac5f666f85aa9a3481215a971a7ce4ed52d96d1f6b2ccb90f4
              else
                if c < 2 then
                  0x8784859acd9edc2aab85a963e38f263301ef312b34715934b175c00578f14bb820d491c1b14980100e81b92d62171d1d6f11116060e0b4c9f528f7f6495b12b20a697e8070ed9de496dd6398f9375d93f184def9123b39bb21c6441f02c5d6a3080e7b759a883266a0d4cd5b4fa514ee7845a1c6553b092f3078ae0561300a1e4d5e32094dbaa434830e12bbf33655143fb54ca22c74a353a8aca3542dd787a81f31a4b9072bc98db0189109e88bb61b493ef48b41ab8f4308b60d9d4c1d019f29a911535997912ce69812b414cc35691f1402776945aab813c88b6c751370b451a2335e81463685ea22710689
                else
                  0xd36635238ce06656fa68b7b1ca5d24dc570cd66d06f36c522b737c806434d1265d1f1a774737836a29618546f9360092a5f8db14c3d85a7b313e1b8fba4b882f8b382860d3228e4d0df9d22c8cb557b772f01021c8d4b0e4af016a0aa746770aed61810d73a67f28c5e534c3e6617acb91f3af0034c73add6ca78d66b23790b724a456e809c095dc71848511a83e6e3145004291c0ef0c7915cd9a685259a74df36c271ae038057acadaf5b292316062600a60d4ed4dd1d0a803625b72afaadbc573baae4de9985dba832f011cbb19c0b43b1726a1bdd9ed975004758bb1d8329d8de3b548988699d51dd4e2af
            else
              if b < 9 then
                if c < 1 then
                  0xb59cf24b8666f53dad949efdb038ddb3c7100e44a8e69b157789998d49eaa380a42aa348182a88585e26ef05c060f182b77c8d32949477156e2d54e530dda61a15dc6b00576b5c727c428359d6d6354303d704f9e669d29fb31ba25efc24de06eb6953c4961d0ad0d39612f230291e054a20cca68d99bec5a09cc45fa3bd4df29bba42ee242e5704149297bad7568f8e5131b01bd93b9535878232651638b4a4de76d4d7a5464d20a4a5319db037917ac03b30c773616236d77b0ad755f2827b925914d119c3c0d8fde076a5b4c4d89d88f16c183412bf6a72e6d819a2131242019d0bb4b9e357dc0b0a35c8b
                else
                  0x75d75d27a2b76c3262991dddc2d0500f7a17e36b3513188c690546657338b766618b6c150a68a5903d53a67e0927802a72d42b852acc30f98fd43695cc8586256a33c2ad159349ad5310e475d0b71127af3babd6a84a411456b2ae671149398386b4dd5d0a094363f379d169267f1acd8a8dd2e1b4652c18d9e25b84fd3c106b786b4b3624c82c093e958b50d9470e65b4d170afa223a6da99ba96b3608d2399ca4d532ebbb7530e5b74dd8a14b6c1cad38607f7eee2e16e4368b82f27d352533641a1dd32f20d6890c98578ac57461ae9dcbe79bb0aeb73b5508abc5a1076701e89f364d2c45866d6a0eac0d3
              else
                0x47790e3e88efb4bae7c1d6d358ee2bbf208c035b9d78bd5662e61cee96d756c0cc1ad5ba5775cbe453d8879ce2b6c169b049ee768a2d9c43421e5ecfea024cd1843a2f7d123233f632c1a1d920d9643c030e818cb3a41490ec62bded39171b657859434e09f8b1471f6f8618ccc42ab5b4b158ba2f7b30b819a3caf2d0479235e984684056ab550d9ec75c1e1070a445b7194add233c3ec6dd865ed4d9343c0d2cd93418408b5b946a6b716db0b25a5cbc4f030d143ce600c1b7ba4c59d7229b9664998268f99c06f60a7b8cdba1abbb57b601a632bab164256e3882812b1a39f3b20acbb28227b36caba5d930
      else
        if a < 16 then
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0x59538690f0cd217f1a7ace20f0c500c4f55643c43cd1a979468772cab5eda069b93593b34db6ec7e2eb761cbb8c1d3d8c317d448e819d397038eb4f2a4f33658ea529a681dae01dd4f7e573bc2612629124d2943defaf5822b5a356f2c9c485331fd7bda8137a5d34d70accc8c4d23b870545d856b1741f822bac774c76c3f658d99573ced36c56ad1d13b90fc8a2c6ded8ea0cd657cc890959da48a9d5ea7b6035bbf3b6251db9537b9b2abccf78b366956216191ee63d794158b48e43862cd6dceb0466077d88b2e0ef9315354e319881c47176f95d3575bc21ccfc5eca6f05d8993517b4ee05ce38482c079
                    else
                      0x5dcb4ba1b22f5f4c079d67915005a2b58933106924061296c9a639e56869f10c9ee1d3f9c74478b358a350e9a8b98d4b0f5cd8d493070d83e3be87d4431e74e702370530040674b4e4e7adf26a78e529bc7dc3609e7dc21a66d1b9163731ea1ada7e5869f681714afbda58074e7361992a39c5f73b4a5426a88c5fcdb0cd5c07df5c98635a54342269133c86244161b083c901d6075cf2c0b2a4a80f81de9572fbf2ced4f837855fbf438b8279ddb5c1555a8d26a827b86510fb02a357a5ed85a5537aac864adf4d01821d9a7e9dd718840feb0570d30c0736a3a426fe6d9da92dc670997dea6c575831109222
                  else
                    if c < 3 then
                      0xc5b4130dcd90f188ca105af696cdc91dbc5f0e032ce9502fb1d1f2750c4951f481dd5ee70cc0f383574f46f60354c80d0dea5905ff0ce6434e017060468acc1eba0e5512750917342e59ef86981bc12182a5b0a7408592b85e312cf4fcdbbd8ae39826da4c52cdac61adae107a028bd0f126a7555b8cb9c29f6772858568218be27ae213a99839573b64ce3579f14dde39e418c74e5fc8f47426d2019061536cab91c689e48b9a2578ddc0f1f54d15b53ca85e96a0c1052e3c311482589a0b6c55322451a0e9a4979286066fbd83c5c04bc25bc9c50097066a81eb11bce786c0aa7e78900b6aee9cf7d56956a7
                    else
                      0x28020f85c5711cc17437687c511e47d0621abc7432d5e18ee01c657fc4262d5aa256ce40787d42cc3c275e3b994593e8ef9e452786fc700d424231074518a1a25b197647afe27e4444084b4b202da75e0a33109a2b518f9d1d6ab2756a4ba13c20b304c57debc5e6217961b22a1851b520e50c23489cd265142565672166d45773eb0e084d11bc8c66f75ced39a654f6ab080403b015bef4a16844610cd388b9b45793aa342c406bd4d766d5ae5cc823f3ceae9245ac859f98cd0270cbc74d50a24e94aae0677e55287c40105c82a5d9348b4ed94e939ed3584de92605833f60a0e1e346827b1d8d29abc474a8
                else
                  if c < 6 then
                    if c < 5 then
                      0x95a2b6ec275a843bf4a1a038cc2d0e25a3ea68e95955fc02d63e5da3a1703775b3d1c96e5b71a8c00e3c8d593c7802aa2bb8bab94b521a6ca3da8012aa0ac83eab04e7b6a085f36e59c883bb8dc25c97ed8f429ecce0e939060799cbf0d06df0728d40b78465759b7a9918ad8deae06d01b129ee7ced378e0d7c9f50961e379aa90f9bd021335e201715dc4e211f87c23740e49cf1bba79f073d9cb64d0a142e1c40b4d2821b5e3a344234c165f6b8c28bc957147b4d4a66d6e816c4b3b1621c3082614efc2ebeb357a029a6c59c538a8c34d508a6087cf74c0cc50a6d6fc192a5d53d1691188a58dd204baf3a
                    else
                      0x13125b4240d20f89e91e4e0b00dd1180764b5a18e81b9ecb1532a910a7a9718b3a6d415004050583a2041f84ed1dc4a45c67853b73f5d79c5db7ba4fc6f2c9e35e9f5d1ed200e83372a510c91babb44cb09faf15c8704fc4907620430d303d4358daae670254e248c2c90724661a7a1895d674ddd67a4a2c81e96f3dc0d2d5818183a5b13763f78dba4bda7887209cd70a1b2fa2662c6b4aec083aed1ad71f694ac3e64a7bb54dbc593b2bdb965ee4b06a8a7d3ccabda3027e559c247a256ae1186e365332f0d2b699f0a4047427a5f3c3c9b6d6b5b172de2ace80b9fca79a8b1451318fab7700c934b49466a6
                  else
                    if c < 7 then
                      0xbe6ada220b82530183e92374ecab6a26888b8a8ea21f020bb19366b4009c256db9b6079ed7766cdefa6b17b3255ade18e3a0211ef4a24ba144ed6e401561e396328c68ee57dd5d19d219e965605f3594a30011bc73305a9a64813929e312580ea17ee4d72e712f12e5e365abc3c46fa25850e32ad5a1ead634e541ed870842cceee829d0d254095056ede19b0c294d0c8ad7f8f2188a024e7624582aa5dcf441058e9afad83a9519f3bdca26ddb56a947ceca37b05d9156812d84a07312a0717429d71c368ae34d36099234fc9e6c4dda9b4346816a6787b62de810facab28bde1e892bc5957d563bd6b313796
                    else
                      if c < 8 then
                        0xd0ab36c6ed2fd376ab02c2810a1ec8e0e7aa56df345a06922018560212d47802c938db03cc5df0288d2f29595655866dbc16729268960e26b5ea00cf921b9fdcd8ce3afb1eed7dee672e87b3c57371a73653c47b09030c6444828e01df63377a7e58cea4fdb020525773264bb3b8ec0a49f3b4bc44581910ace3dbf096c6beeec5d16279521e85a9e641dfb46d10a096ba49ac5ccf0054ee008957256f5971ae858d0c07e81093a8901e549f9bb1ccde1bc5fee67cebc2c0cb10ed90277cac7ba56eeb404a2376c99f3b954f8b8ac831023290a5ed7757030ebaa5d909c2466c64dcad24baf55834aab82f8787
                      else
                        0x2e5a68380b7106f71a4127318fbd1d21e9c4f206d639f112e144591424794f153c4de63b0a9ad84551c6960a72e41249921b697747e1a5c475b62d1557434d8636a77755949a10574f032be803afb2a4e294cae40f852ed4ddb074a60cd29e36dd04f974e3d4d4962dd6ca4d4219ee406a5e17a4879f92997845501e026299492ee06c1f990d2c1c14439e18b0980ef9943c8a464f28bb097711f1b7b1022933099a8a071e86a1e6ad254d7b23ab9fce2f16975de4775e82cc6f59ee227290c6c7ace8a0ea7cd673a45cc42f9b0dc1ecae2ceb8af93fbd297aa606074c307080287fbe674de14598801814ccc1
              else
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xa95acac6d57874236a041c7a0d4d6878095dbc71dfae794a1618c4f2eeadb9dbdfeadbcce12ebab4e57a4b28e0875c5634a62573489d134226e0dcb900d385df50e64c9687019888d21d3404f40078261e930b7181762446a80234d04029ab77e2de64c15914695f1e2abb8d0ace0af2c26859c0118fc634b1d667617f06ae96e0f09e50e27ae1c0b3fa971ab5bf5ade5079bae8f474438831eb671a50991c35a86a2b86978c2470db833669d8f685dea163b62c152d95f2b3b8b977e97ef13a68fd00b7b00dd6d20984a1915f0caf9136005ec993c1351986e7e4d0eb8bcb31f69d7b610f4eb8ce1a9168679b
                    else
                      0xead352cd9572366b8daa6034bda7acc6f76a8487416bc3992127189ef290c131fb7909d1da888de652ed60e4d73f5f34d2f1a9619c007dba105d4a608aad17e1b60cdac8fa26991b0707574e93673af091ea3e6e73022552964a2e8167daf8785641e665d8f760a2b58884095df10e1718c6752b8c237e9c11980f8f50b21823dfc37f2d81bb8095698ec71ddfba8728695215d9069cdb2a6206158e80d19c1929247e0bee8364107b96aabbc53070c8d328d2c9271aba0cd0c67534f3b506a5e7108cab37729781268a78588358a8f2689ebf0848c5f0e996fe5651bb9899252a52bc87d15d583e1e332fb4de
                  else
                    if c < 3 then
                      0x42365921d6a8c52e724335df46e57c788db8a70ce83abbe45f18a4debb9cba1114c663cbc33aa1a34922a92537aaa60dc1031b91471fba323bbc9adb35f411cafa9fe9ba6c0f1e771c217cbc6a67e24c234cf203dc231215a798ac299db649598f9c458091136d65416f07ba19e8d3c9eb861cb38584f89252920d1506661ae6287b22e0d2ed8dbc88d828a396793809924ace02bd599b57329a1ba78b5151a57e6296f7babd88f97750180f4835bbb0b34e205e7f05b4ec7a69e37ea924d3600802e04866a89e6bae426a40ceba70d2d7117e0d0245c19ac9274e81442cd4530e2ac01777276c22071566c980
                    else
                      0x61e4c84a8aea8cb11060d5b09948ef7423d0bcc275670652318471ab4104089a536eaa94a6fa30c01b99697afa6de7e02aa322d832ecf0a594cc14fa9bc2933fc9c304228c3b3b9fd945fab4912be81a50df5453bb83d005be620f9a226bc64ca1a4ca868f0310584c1898887d3b23d12096471b97ba0ec52c768ccf61dfbf0c7468591442c4ef116499ac6a2750f3512d885fb8cb5c62dd3a75e11145255fb402a6c9f1b4dc9560e3aab87a833933a264842add7c8d5be32d52b2f7d7ab5eb2f34d869795130f14a67c44849f68f8a75372260bf93ee9975cd6b44d8506f1c4ddc9412e82ec46e30c009560d6
                else
                  if c < 6 then
                    if c < 5 then
                      0xbb0acc15d26c67a7f3f24e7189dcee942d1b6b02ec8d58f3d9bb4e75274a2b6349e86d7cee9be1057714b748f8b5db4903af155b57126a0dc3bb925334abb3e661636f2ba97d94bc0f376c13a96500b0a1b9b27ae452a20ece6c1a82cda9057888531a5d2bdcaf3b8e0c9d7672f98fe38dee1e536b2fc1c7d50c01e67b746794fc2178525555c56b5ac40f9e3cda69cd9e3049be2a63ca095e350d0c0df2c255983bee3e008ba2390afd31917e1d5622a611a216b43d96530e981611af843777cfc686b21051dd82afee2c6b0e3689ce57a47ba618d1b732a1f396e736a6bf8aa2eddb698f3da0b6acc9998a11
                    else
                      0xe74e957a8b1b6771a44994790ec44cbded1948eef2379a6cab954819970e003c285dbec1a29b41de196997213ab471d5d0196637593b2d49a5043b766a5608f244f3d239a33573319abb0d06f2cd22cbe7c6ad91041877ad607356fd266d345acf356a37b0386e04974694889e65722d2018725ecbe411e420be505ec288635b7536974fc0716e74d0d5b004466936b595fdabbeebb5e993245b611746ae835b121874824da9226eb1a3690d05e513179085d6afef099101ad97a625eb41b4f677769519f1cfc8dc3c2ce1d36d0118979404ac9a4299dccd579e6d22708be9b81bd8dba6ba98b0ca7a585bc614
                  else
                    if c < 7 then
                      0x86d61b92dc1876c802a91230e042c0ec4e77e48e048a62ebe63cef909cd86a243b9ec3ee7304ecb3682da65dd119b77289510594875d83815a204c68067373b2eb6aadf98ab6510cc002fbae37225f727431132d08505248d2fa3739542e56aa59151d40ab5255dc1f3e702ccf3c5f95a4a8cf7ac5c73774394e8ac50c3b7c815b7820915b059b0a8b4f2f295d5c04fa877e4a80043a19480c9b793a217df1e23df42534d678d4e279968bc9970059c0e848c05c17b34f8c79e50f52f03145b6b463afba8ea11e3ca5bd9c0bcc555d4dad042a9bda86c2fc28cc79cda7a67f6e8f61c704e8c7d4ae846ac9495c
                    else
                      0x35e85add224fa5099b8d53608fc41edf8e1ba4e06ab12742c1ea55ec1b4b4ae71dd6066301494c924def57284e093dbb1d22b865cbfc8d6153787ab004d16e486832374a5740a6017e0c626f85bbd831d8dcfa5bcc5ba9e25b90451b6b21954d936b39aa21b32c65ca434a18454692ddc9a3e8f3ee2d96d5928f0692e444bdc0666ab7dbaf434e3730e4cb7c077def1501ba75935eb5cde259bc2d3c3406dde4f7505503e58c421c1af2d25cfe6776bd47225aed91c1f8c0256363830c5af4cabb5d7b8d6a4538ef071d4e7168297551cb920f95adb6d94e02c73a4eaded9e568654bd78e989188467de2475eb
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0x2b7e3830adc94af8f1b85047492747eceb1801b018a7c65561dc0913c672837afbcd383962c1841f81992ce8c41dcea25d3728961de40e2aad5044948ec64722cd0f95fc287e44b45f10ce32ac412892e16062e7bd7b25b776edabb9f73b36d43d35fa1a008e7c470d711ab44ee25ad7b6d51ada7574499f51deb82f4dae528b8d92cc7a49766029297c8e7e033fa798a5dce49494d6887b1fe70c6977532967787a0742e66690eb39f8a8f161f04ce2e38800c21971c3b8ae1eaeccd40b426310cf04c28c626e2be20bce934dfed0e6b40f5b390c605262a8f6da15452665c7a56d5a110e5a8732b3ae7098af
                  else
                    if c < 2 then
                      0xdf290033028fd0f4b142b683e4f265502182e567165ecbfaf07892ba984900fab8bc796f4a886345f556273cb7e9ca652c21cdc1ff1c7aca66b9deed8b7455d1b3f46bc3eda50a1055a755ebac47ecc2c6366813b822d068999012b8482964a83642591da0c191e38250fa366221755d721b26a3e91fc23235677c541c69a520a02313307528267064f0d4e3c8ec677a4344816f8d47b613b055a186bd1f1e1dc7c68f35f736d15f2b9bc1c783842b294042e1f0b2411e95eda625fcb69e980fbf202b1f0047043e0006c534ba403a05879df0223127366f66db0fbb1baa1f8cd81d11d9b1c6c5ae48e1509273
                    else
                      0x3dec08e45568df7c8c626477ec8056967d8d0e86799d1116470a8e476b2e6da126555289c9787bb2fa416bc28bc7af260060e6c5c76525291e1683c5563081e590791440e2c99c80c2130ca0eda5e3c75632eca260fa2c66ad561254a3df04e8b87dedebbeb1b662f580b79698755ecd7cba7742e2bfcea0abc79fb23872b625b210127c20b8cd22c9b864f2da1c3e4c9794c0aacb760cc82588a7e11e89ce4567cc4022ac7e755ee2eb705a37eabb84028edc0c2d851ce0d888baed12eceb00782b888524f3289ba1d00113e8c8697a35d77f96cf8de2d73d2df6a0a99ed3b61ada3870d5c8ed1c4dd88849fa
                else
                  if c < 5 then
                    if c < 4 then
                      0xea986428836d35578c005832a9c4061296a24afd76bd594b2e8ae232a42ab8320e3d9781e8b2fa86d0bcd45873eea1e547246ca602691d0a82b4e7ea5520a351828188448953426edc2e75ba1d03b0b2fac42859f37266b002e789b9ac724488eb64cadf35a55c7e96ce1bb3142bc86b22f01a41149d71c9ed57ef42dd4489bc0940ecf95af960dc62978e7e31d4196fd5aedbc8014dcc23e926010004a4bc2635c3e120aca092ae58a24827a8745ad23c841a81269084057903be176f15d25da055bc9b101879484bba7a027892e32495998ed7c57c5114968e189998a79974b7f2f822bcf7c1a4b309ef4651
                    else
                      0x93c1cb69990618c559a6e85f00442255ecf6951cd05b4cb4d39f374e53d18f4b504e11c5cd9dfb45c0b62305bc5251b4685a54e23d1f6f76aa9b35896b3d87797ba60bcab6aa6b9d35e2705dbacb23773618be8b7ba16e6d2da30e9b1db739aa2ef6d10048c1c8532e65b6db38c3214a3b43482c54c486e498907c4854d48e6e513b37e8c86eb6c1eb0e0364595bcf1cdb602518e41b043befb2c19cc24793cd24237ee3bbd319d4401c5416f8d1da0ce890cc64b66393bb78b1aab6f78d3c4a388c5b1dd3728583ad275038d5cef11a6168174116cea94a047cd372aecf94eea3f3a1682ef0713665964a55c3
                  else
                    if c < 6 then
                      0xf259a6b5fa218af0a8b5c1686e1b5dbbc2ccc1ea5269d5f071ead60a09972d6ccb011b4839a2676654cadb775e658efbae5c845600a4f1b6e368e47624b7bb43ad3c90e5aad2b60d0699c5bf333a5f5aeb0272af9c29dd702dc39abc53da3eacd57df52c8405093b7812d3f8eac482ca5da8426a67e4c153bf86b1a070b86dea80eb3ed744c1938b930db09853911f185c5f13cdb333c20a5754d840886d0aa1d7d658dd45c1a810559c49ae9b714eaa08806bb288ecd3561566c6622d05f5db07583b2351e99422a871f93ae3c8d3bb61aa30ccce56502af1871096e38a65e65c92be63c76dc4d936d84f7dd0
                    else
                      0x406a34ce028e9da57edf356073411860bdf65290891739cc50966befc02841a65966be532173c5f6eed14ad231a83965044d420cc807962368077eab248cd4ce0244b98e78229d2ae0baa40af1bc7ae8db45a311ec6c4466e8d0578fc51137790ccd2b5449a2a626d197157bfb92bd6f358ed139196b7dc6aaa3c0060510913c18c545186821dba685d38d66967252e282d5f5fbbb6c02b8a212bc8ec16417010e2f08caf158d94c27268f3567484b1b091b096ea5166815a48dc4a6a11f3393d90202ee239e003a476c488b90b6e95b6a3b9056a2f0420895c77b98978e27b4a22f8b50117896776b965b623
              else
                if c < 3 then
                  if c < 1 then
                    0x9e1a09b86ccb6669b45eac9b40464abf42d481fd35ddb61c4204c8aa15e38acb42aa0d7ce64119267ac35da5f8ce209ca513f21eb6209b0636cae9fc666579afad9522f713545c8b61039581c51570c0d7c452635aa251884760b503718deb20bdd23369f7ea4f541ed00bb8e62d2e5da9296ef9e0c58eb8b64f33b3449c3b5555cf367018b5d9adf916b2d95fbb0783b5cc83e2b85f3990608ca370d4071c17c661abb312a6baea234e8a496b1783992267a9aaceedf642fdec73c8eb860d045dd28fc08bb3020b65eee8589612f21680d96b4529b3c89337a585c19b916714527e1af8f1ae0c5de2dacd0a11
                  else
                    if c < 2 then
                      0xbd4d701021e4e613edf2616c419cbcf242145229a6e77bf792bdd742e6b09ad890da7459118d7628a389c1521a50d1053b633a9f4c2ab9d14927204d6e63790d21c3483ed971b8b563a43a29e7d308d88de6cc5574744fa06389ba61115cfd7733b494a37901de4ee52a044e20aa4f29d9a5e04bf5da85288f52481df65eccc376d863e8531a040f03a769e4c74d195ca66b4a32082fd8c60d7bb36d965ad68f16a86ca0e3bd54c3e7295b85c2b65e769e7c9759a82888af2ce980599dcb9d950586ec2aa00d2780788d74592eca7b39064c9f426b86c9263a9e17b2c69b4e4a9e978143131625316b5794554c
                    else
                      0x294669d6471f84328697baed34ade37cf8b457b633a99c070dc3a36284626750868ed2ed3b0cb0d57d09e027c68090a0ab897bbf002b079320a73d47ea73e2885841cdd3f888edf3651c3b46f8302b321a5650742d249ff0675e7c3efb857f0953c84029db253b977322b806b68eaae22ef893b85ecb54f9ec7a837c700c813dd3591c22f21e2455a02e6cca06b2f63b4ea2653b1e4b6cc6b8127c4b197a9680d308eedc22779c695de195183b4636e6c8a3618d102466418378db317579be55a8482f8a180f336332cc20828b5582055574c142475a6940ba4bc19a2dd893a28d45ad09096d4191a5b1a6716b
                else
                  if c < 4 then
                    0xa9d79cbc7e9d2d27235ebaba6046ed856a40f300a06e082291729959cb56b18515f107542ab2d6c8421461d38c73508f24fc4f0dc5a943832ebde3063d5889ed154995a9e79a77de934e01c736ac01e264900ddc6cc40f3692e411e52428c5ac91e53150145224b69e52a355b89354a9eaa3a01c047980410915ec1ca810b9909ebf86ea9682483243ba8763741b5a9c0b9ba98463e375b72218d42fe2a5d2b1011108facd08b3c16f55498d319583be251d786baf04040dccd07b01f97432839156b08a3e0a6e6a4694ab5347cef66eb01b7f1d46da445e63bc4f7399aa65d304439646dd7404669209b79ecc
                  else
                    if c < 5 then
                      0xed4923ab29f7d833d1538d0d554cdf49f82b466a6422bc024387f89ca0e23945535392d44550bce57149b691fcb4b33280c4dfd0e316d8e54ad724f45e724cb2411c1e920bde77f9b2c4ea959003944b96229a152e3bd09ec81e24bd6e97628077404139b5e639c8dfdac3d50e9ae6d254907dc5a6e203c3371cecb00c588d59d575d18af26c96951a1eb962407a9df4d48e1578a70cc1dc27e666de959bc5df27aa4010a2da8bc6af7f047d5d81c260b60d1c3a98a076b26b756f14444c45184612bbc2623544586c37999e5d1eab0cf5a59e60a3dc3332c8df0fb59900eaa3ce5fa4d567c38d0ebe344f0ecf
                    else
                      0xcd5c0b4f6c0678c2b43ddb788ee2b245664a7fc8f36e02dd85cdb8e6a11203a51188d8a68425c47adc30b27971562030342f1c0839addcb468f0dbdde525b44c6804d2535b995c143851d98c945aace7f0b08ccc0bbc4b5f694d79b330b150ba8486765680fa41fd6a14ea88c886f97b63eca12e6fdfbd4fb11026c9b15e30d8b37232b3180b63d13c00aab4c661f463c9d5b0e8778d01fdcaa0c0a166c050c4ec81ed672730a7f061d3d93e53f83352dd74c2311e4075878769818c547634ace5f39f6792007380db895514441bc4ce22c329dd24a7509864f0310df8e334fa0eb59a69f34b2ac25f3c772d37
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0xb877670c97961cdb268d03d1a6b79363072be880a76c66ef9974507b60960b7980822504c540e1c207fa206e8b4e07684922921a5ca17b1f32e2ef2f88a2ef76fb51b94223ab9ef901ab5b677f12d8ad99c092401188936eb60ab154fa8e07e1db97884b1cc23457a4a35803050bb92c1b6c598058c67a5606b5b12cd55cb85a13cd368fef2ea28ea4b758d27bd84147b257dd217562440d286abb18a1a69420e3ddcf530922085b525c6d34fc984dcb486d66308ddbd539d966bb1de9559239d0a243c9428510d0e2dc645999c10c6927caeb58b82d074a44fb3501f098528d2c0b59ee616658e362ec41af1f
                  else
                    0x59a5e8bbb31ad6b5a7cadd364b587b69cd48a9bf0784f257aad4559d2a48022a27e3a70eed227a52a16da7b6582b701f02dd843bcd910623e6739416603b2727c69a031863d97b66a919cab5142e595eec7f4354ce1e680c4ce4b4aee5ce8ee9a11c3634c163cd971cb58ba5378398705dce935b81a5e7f775d8d5946e6f15a5aa5a69091a62a03792c31652adaa7700a211cada58ce3b53946b24a6107d640018d6e33252a8af29188f3870ebc024a435c22269f3830455fc1fe5d2833eb1f17237001dc0b8d8f9ef9c684630d32290676f067b0b2592423fc74225341f6dad6e3db280251c5f67b4165207e5
                else
                  if c < 3 then
                    0x5ab2f8c0881ec32727a57bd86720ba359da8df76472f8074125ccde36e4e4630eb193bf1d8553626ed90bc9275ecc1e3d92c516966e8c4caa04d658ab535fb4587fb76266c4e0125ae95e7277806d4a060d1199b108e3b8cb0242eb56e820e0a3536070c2dcd7fc4b954c875899394324ef51ad12c76cb76d2233ba4c923d5940c0faa9cc8304bc001cf36c051c06e6e1db405d2c22715bc849c8934d51c6eb45cc971f61c1077b0ecd5f9d236d14ab746231ebabd9bcfaeac8944c38ab7af2c281453d98290214a2e44d56fe6d35bc51c72ec1e5f983495abc6163042ebc147a370a360a8ecc9eda0c4ee31c3
                  else
                    if c < 4 then
                      0x6772c65999471d21334b50d15c2dad362040b692f5403afb686ba68694b73f4386a60ce8acd8d98f9a5c5cbc75d30918f1f122952e4a7d3b1398fcbc6b4b251aca55ddca7aac311e8623cb146ee7d916af7ea0d92ee4d0a5004bb5a1ec7eb84b2d250f15f83c11336978cb92a21811305cc1158a0f3cde907819ae68f9cf46e12724109b115f0ec0870d5a213c4361304743602db45434f030b5f9022ab9b587b4018a294b35c1ca6c0a39470a7b9e87f6721a746659cbb344d63f3ca051092252624f24c66ebaedf80a178091b26b113e89b1b12622e5c6746254a410a6b000a0c55e21c57dc346202177a231
                    else
                      0xc274eabda19dce123b11d9750c21f737c3248037b0347e176640fb22b5fc7167da1e6779bfa6313a02837959c884680d4db94ec5b4b7139979d0509706b98cc98462284b857fadc6d342fb2d43fcb8b4b168ad55556884c2e78f4873e85a292a796edf39095ddd2b3c447a4e9a46384829748291e0ee1e675ef2887b6b054f3efb3aed035834525f264398de7541aac1e487da1253669ad4260c6c20637b23b446bb431bc52d6db0a3651ef1ec27c0ee4a77ac9e7a6eac5e0aa57d0781ef008b7a17e01aa09adf12b6b3936b46d88a89d6862973dc7ee89627005a34c541805c190022225e6db6747bb736dcf3
              else
                if c < 2 then
                  if c < 1 then
                    0x1f84fc7ccc08c65cf086b34d6212481a828173c8e544d15613027ce0bac3a64767af4a0a06f9765e4f22cc458d971a60a4d84d2e9d80646e8742f829d317e582e288b9e1ec38b071509cc3e689a2d808338a83c8df0391e1c82a77bc5d52dde393be73c1f194159f1ac032e01b2a7c5f5741df34b402143baacd87a1dcd2c4a99008f96e35f8670d50b9167dcaeadd43e623b8efb8c31c466b19672f8f1a96133a1188faaf9ed486396104dc2e93b779e01a827a8298f3576e1296aa57abbbe2aea9fbd11e72a257f20b4f291d435088b76b7ce53080318b952a33dae1e65cd053df6d187c088a5f760f997a97
                  else
                    0x471e363e378fee08caa183d8a693afddc74eb8b69477468ba221a315513a44e5bab95e0eee28264168f3db996b45829b5062b13c015c7ec6ed538ade14b32fcf05a9763e60af061dd1115bce33e4decdf593c969cfc093208a6952942adf736e7c29af697a06d721234b3dce2345310b5ed861b0997d58a066340d52b73219a4241f76b5794a1712111f5cba00bed604a9ed6c5b24753c6d115307256786d6e526dd588d5a50f2227a8d3beeb95692fe87a21d48b795b4d2e61ad95f32edfb05db094042eef042856257526dcdc184b93e2a227bd23ca0d7d6dcb929c75e7aebddc7065b6a3a9a4f36f81a33c5
                else
                  if c < 3 then
                    0x5032e1baa961289644188084d03c4539e708a91292d1ec1660d2d7dd3ba02580eb0a51afa5fb78e8c3002d8408ce790487b7008732396950fbf273358db829c449b259a8da59310dde326279009ccb15a84d07f0b9a9f9402326b8630cf3012195988a064af49a9cda14ca273935aa660e1f0e3ed7766311a0f08d06bb3c0e783329e1e8c51ca1cb45735628de8826f09b45de7ba76fc67e5cd805df3b822f49e312697a2c1c21f90651584978b6484c5ef10341e40e9e35fded4073688dd4d82e27765ced63ddbadc4152870a98c1d9a81f529780c07bf1417c98106688a8bc7177cb1ea763156b93b841246f
                  else
                    0x44fcefd8d3e793a0c650a7611bc1ba368045039a29e387f33d4e6456506f9a45c8d92937d6e04fc9fd66ed2bb3124e32a5095ceab50e0f3ac1295e89ceb0aa1f4bda4a875830b2e0a2e3fca0a8dde8383ce6a3efb6c37ae7a02e2d4e5c645aa99f7e32c7154d7e39b1d967161149eab3c6ad3c3310395dc97cdb75d93c0f4852708dd08d58ae75a21ec9db21d875aa0327931a3d0a10dd36792da6b00cbd299481a34104c8bd9a2e10ddafe7ad8b7552b7b1a174699e5aa2d34aadb8573bb1833cf4068f92048d77bb2c71eed52e8cdaa3c65d28ad0b41efd9cd773490c211ea6107681478a07129349c2dd75a
            else
              if b < 7 then
                if c < 1 then
                  0x35acea437cdd8822e01c8b17c62b3369d27c5d3c687a22ae42e9f7ebc7995139cba338c3f8e1be3cb060a6e37d53e39618242dae7aa897ccbe08c9074b3856aa68df1b4d8c180989a41f022181db01994d99c6805ba8fd5c717903c4de8b2bb4247016eb62af32e57645e7812c86f7f4b19051c60b99c928310d345410ed729d291a5e327c31304785687bade86fccf5950e65fadc28e4138b3bc0c7b5cb9e39f199375d85c5a7a43566a54924847c9c1aada1d5b279e70056a7f6c676af70b248c6fadb7da5299ad84b25e9a7de42b07a6c8b0102c58adea88104b0a33f023587b46cca475291987c824172c
                else
                  if c < 2 then
                    0x5488409167118dce99516ab1e828e1264b6b6553afb2822a360909b9586c85329de0d4083c0e58012ae33a3f0faa0d4ac314fc3ed3d874f9eb78ed7bd998e74c1b8abefd7080405e82a4e8242e6a2d68e030eee1bcac66b4f4406abd27eb8200bd8039451dc121b26a5a5088cd839869cb40248dd9f36888594e69e17a093793789649b7b609adc76f0c8fb94ed38553e0694d9ac323d321861d846e73822b7812596ae58fb9680e24445fce60fab45bf049d059b66d47d997e3b6e4183c35ec53adf499a8eaaf321d06402f6de2383595c91861958314ca83377c228b0618fa4fc9ff1b463326d595cb56f7d8
                  else
                    0x46db27dc9801adecf20bcc69bd895c36941384aea2cbc995197952cb0d5c4d828e05b1334c2be90798678185e1eb30ed7dd09546a2268232626ee94d030c9d037868c4a97c896bef12a2aabe33c5be3dbba05b217954c75841247094a3d3235fa1c974383ce70b2869996aca5b1b415b76555854cdb2bd484f069957c0ce2fb4f5f05062bdac5c34c08b570b9a845a09e6b481b888c98c71774169407054aac87d06d0d3b75eb2b3b697a63053171d55fbcded28935cf08900e391d487e0ea6a19290cba32e6daa342d5f5323c619cdad925e4e6436a67e2cb4f30613c98191504878d75610d28120550c4d818
              else
                if b < 8 then
                  if c < 1 then
                    0x4847717c83554a573b591dcf9b74c1d9cbb8b001d54a38fbead587b6144ea792b6d35c6f6a4b4635fd23e72bd27c93f548895572ec068e8e2f505aa5a37b8239c4ba6b9d0cc61dfa423c787c1593b5f0781829f755aa028a28edb90c83798b970ea491587d104788fbc9ca41b0d10c638760434818a88d0290f1ee665669b1c5c76c484ae90b6786f47b5cb4c41969ad05dd6828ad84e6ccd7a6246ba8f180aa82fc2607230296241478c8e289b84196cda1ad743cddb820e83c18d4c76d128f9fcb2eb3b462c5810dc8a0b42d8e8b6dc08c5457466f084e1a10c97982ccdec1181490e373b0aeb7a58c5dea5c
                  else
                    0x7532ab220ee5a1a484ac5be35605530ec0ddec648ad49cf5685935165e6525de40e4ccdc1619a352c6a58d03005b1c6cb90d8f914b978a2e1d18fb845df920c223b4cd9d374b274aa8bf092483856f939601db069d6ba75eec4ec74b97de6c6655edd37186d9a34a91cdd6ec253759ad088edf35b756c669a764c6703ab9145da4995f125dd1ad33badebc9193c7061485fd6eebbd916bb631cb68c45d42143260138b45e8919ee22581165242ce816db27684425031915750d37d44f28ecb7a345811bc1a72d0a86d79693075604a6da497699db8893a14650ac1b0e1b965161767549c76f9b6d551c23e3f2a
                else
                  0xa57910287442439401c451ebb09e5719cb57521c8e1864d3e7242d03421c39010637ae4169bd125b95619776e670047b314cd286d3f4abb0ec70d5fc70ceb27b3425521eba2395ebeb6e1a3dfece8a14ecc6d9d19412ea72653636a55ec08a2c36f6759781022ee97b5397103c301cb96aca0b8e883353e98c2eb127bcd843a7ee4870169db427c3161a1a9c71ecd00bc122119ea9e4109f399f2c5b954d92708b5b0baef41ab0c3c09875edacb2bc531974254f562a150bbcf1add738ea4010f2ebb55e3cef3cf115f2e017883da360e6a9d6921914c92d9045708191734862f91c825b315ef06841af458876
        else
          if b < 4 then
            if b < 2 then
              if b < 1 then
                if c < 4 then
                  if c < 2 then
                    if c < 1 then
                      0xb70a5b0333848665798c2ca3419cd8d62c69db2da02c72bc186ea0540e983141e1328d1075640fdf87071eb132ce2d966c9a51ee52e40c30dbd7cab13e63323a39a3bdc19d933850ead33ae4389c25da69ba8c5e30bc1eabae5c7decf290261406f8703ccdf29886339282c8bd288d6247b75a9bb4975a04cac5f99057794efde6f060a26c9f2baf32600713942cf3f392e4515307da988250c9f131328723d7852ca086a5f164f4d8eaa17b9a0c0d5463581814934b866f0455d33169a28e4fc6618df20d254011d5b4fa039ed68734a78102aea4e253149b10031ca55021f993c327ad968d0165876e1fa57b
                    else
                      0xca340c42d084e89b1eb30022bde56c60cbf300d904e24a2bd086a1f2d5dfe4fafc34d8b5ac05062bb69175fb47874605061a5902f7e62e8ab6278bc4b2d6f17aab2aa0c1001631a33a3c8e753c0e4cc86a21d8d0ed96da69d9222805bcdfc5742aedc939718049b43209b01c062b3b3646484df4ec242238d29dcbcab9aedb7c4a9278de7d7e430de9237bb827a6c89622fb19cdddbca7a48524706a767736c50b67cb350a2d31b8677598e227b949c9fc3219a43d9d2b9c21b49a19e06dacae7600ba9b4ec494cc13e53bee99a6dc439894b105444ab580da6f25890400b4ed49294780badaf6ccd6243cc63a
                  else
                    if c < 3 then
                      0x7c8773b0688fc6d832456d3198f4edb725f8a94e1a8869fa8c50a3bb03bc01526b0b42398c3ec9459f1bd3a71cb01f3b8bab9c6893d92224766ddcf51657d1b48ae4233e5173a104ad0b4b310af72dcda253666c3e210511c17981946c3c828d987137db52589341d0142d13cac9970a4798bcd44292db2377ba95eb226499ebb4e1da6ace2896df1b3031f30396f3ddd5562fe183b3bc86caca298020e4239b40f83ef81936371bb8fed85b81afe0066ca4ab8da85c109324a529c7d0a18b5360b6e54a34a3e3701d982c4715581cf2473ba1434d2b089bf2d6f1f00e4069627b2f627427c3a3e4ec9b018daa
                    else
                      0x7a63e87601903dcb4c6a0206d1242950a855398611b0ece450fb881e345f438068dfb8689b920eefad434dc8bbb8e125a7aa3c6de369169f34979610ec1ded5db66ba8068388980c1f117c5edb2c1b66ebe250e5ae44dda129ef0ce8cdd4aa5776a23076a57195b36be73583650937c1e86b06267ca25e83cf902e783b0e9ab6f120cecb0f68ad3b81514fc37548642f8df12abf9e2956ecab832574ee8b19745ed79a2d14955f24e890ce5186f2236f3adc45dd61e059963a02de2f02b225ad210f00d888bab1736e9a505587b4051551d7ce3d53b7bb92abbbe5eb18394270e6062eabec8499b3a6dbbc5db6
                else
                  if c < 6 then
                    if c < 5 then
                      0x8914ef926ba8111a8972be7c272c5abac446215b218db7aed4116fa8ea61b66816767c87b3715195684518e883084e401eb53a20fb628c26498d609037bc95ddce068d6cd45cd58bc16ccb23b9d43a049b7c70b97807a9c1fef822721f6ced082933a4c2ded0842ac0a30aed302ab64a560b43132e83c23cdf77d96e063668c5aed85481e15518b5c2afba11a13521d26a2d5407a40f5fac05b72eb19764dc5add30b0f352cc8ccc1ae9a4e3cd9c5cc6fa54941cab607ab3cef6c08b9fda958fc7be084b45d25a29bb2f6c461ef697d62895319e1c20b0297acd1a46261cea83104baa158ed6502dc939526684
                    else
                      0x62d119039b8056c403c1ac9416bbaba11c3b1caab563caf233331faacf0f7d3dad107bc9963351d114bbd22cbbc92ea78965328670321aeabc2953a442a50e683ccccb4ee13b4d8c204dbc35e443d168db37344ec748bae6429be315a13090c993535d12fcd489482d264d5e354499a22d9e45c16b9edb50d66c72de1b0ae273c8e0ca14ba5d91adbbf33d2899a1d5b56cca4d964adbede5b23085165964681f6bf633292a122a743f7d0b62ccb725a88e2f19a62dc6e3f1f25be61e4700b0a13a9d36e693c76f62addad8ef73bb251ba8c56de3e11d234ec13972a10110eab5ecf1233189b6a2d9be52e87c17
                  else
                    if c < 7 then
                      0x54838e73a6a3c42a16c78afa4824822f11f9be999c6cfe600a5cee1af76891f2da4cc1475f519412a8fb758ec1c99c24dcb7c38fb0e71ce851b433d8f18db9a01cebac4d4c5913d95760aed1f104becae72536305eb9cabcdd1d42335f8790884ef0d1b0c1aa12e58d1c7003ceb223de22cdb1142a5d75405d33e8b497818ae0352c9b22572c915375270d8b6df1753cdf94c63d5e2d74d0780c6827832dce7eb03751639c1fb7eb85d49bc830c78ca22d5237b1dcb647a534b95e98d27c20c7d2492604be1cd151aa5fadf20b7d666d166a97386d7c982e51d9e9921e9a60c54732a021cd726a2b642d6b4f06
                    else
                      0xc79d0539fb21f1cd0e993cdfb47614beadee6dea9184cc7cdc50e16c0e53225c55c1c82fdd1e55c35ef7b8fefa231624688aae1b2ee003398c312da9ca77b49599dad1f6f0ab7bdc01cc123c79aa0b561e1cc907bd77752fa7e17cb5bb3ea05d1c165d7f122c00013ab625373b269b411653e0c6ef11e8714f0f354c9bdd61295f69af3810e0d454d84862b0359da80d2a194c0f338628784840a5eca6a9a12fbd9f332d892d014d9062964ed9143079fb9d148d260255e76b7aba68b5ae16046c0b8a678c8eec79a39f5803690ac8537096b8527097bd81b66349057e75b272d095ff24da88297980f8de6481
              else
                if c < 3 then
                  if c < 1 then
                    0xe95b3992d49e68062d52edc5d178c5ec54d4a2bea212518f882706462b06ad63e22ddec883a677c527328b1189deda81af7b510fc3115259196293f50b7a071c58a37cd99d48787163671ea0065a2c723c0724098052140711d88402e758d9966329d6c4a285c49f259da80b3030b4167ecc55a50fef609c2a2f1e008efc54d0cf712a281ea2735818684151b07ae6dd5694771f94574fcb60aae8aa7cb1b4328278dfc5443233dd613a195eaddfb11bc0bf16b75136cc36e971bea360f35110ea3ea24bc695ad2c022f5639e029f118c60fd120fba0a17794aa599a7a1aadb4251a54cd690b2b2974eed5b024
                  else
                    if c < 2 then
                      0x9a0bcaee20653fb0ec40dd67638b4c589c9b798e8f61abc0d3bc5a1065b9d53a4aefac998f38211ef37aea71300593f7240c080aecfbcf5aa501fad0e15a5b0a999d15451a411ab5622e36bdb6905e3dd568422b1609ece375dabf17c73c8ab11760ceb1d5f494e9a5b1f0b9472d990f710db325f7742dd4eb2d92b6e068775d0290c333da1cd695379ded60105891b53ab94f2dd2fc5e22a0ad465679199423b03ccb39a4139cd6eae5ad6ad1419c2b89ac7b485388cc45b6803c83fc4f19321e165a3cbc2a5cb1e462dd3a68155a5bb4251f05add60bb122564bd4715d939cad9564d865cdb889bf17d53a2d
                    else
                      0x98d63ad7496c85dc85f00ef924ea6109fe5355fccb85521ceb812ee7427480664d60acfae2f39ce8832a9a18208935e53b9d1938948e5d6b92a867e8cc216b54c70c8222eca6590a05fba71ecb32d0430ccd8f20d91547c13e7c4d164bbb1730ce407ae6eca27b49727ca2c04cfaaacda55e6b3dddba87ca25f1b585df3bc6f0c6b21303d7a91e85f12d377c21f12009085d05686bb594b4ee0787f631970d15c6cfe9f53b1334376f7235522b881bccba6a25ef94f202643c15af0b89a5d3b57b075d309f3651021e10d03b961eef9b930de87470a1a29e5d30f50cabacd63009662af21569a3430638cc95dc
                else
                  if c < 5 then
                    if c < 4 then
                      0x84098e00044028a04768a3f2f378a75bc9e60586e513c6dfaba4a12884a76576a1ef9171106770756306bdd8ef3e8c847cec2745bd28e1458a982ab0ef952ea1cb6981dca799f7abcdd1fa24c4811d3bf6e19ef524179c43a59924f6b5bf659979d9c4c8475ea016629abc9cc93eb8b25e93ae912ef0f7cac24e17ca15aba69006b85ce7885a2d3591cc0faed884b28c731567c6c1c474ff063d17208021835a6aa4d100f47e9aaecc002ed2f1ece2949c9ac3d28af8d8e96e60d499530fa520ee12a988c781de95d05c97b740dc8d095493325a5f0ef60328d5ce44bcda30a8555dfb7620bb49d9b85171420d
                    else
                      0xe3969934659670835e999118cb46566c8796e12e261ac8cd82e8cb6252b481659dd01c3eaa6c369630376f730de6c229a9d8d2334fa5b36ae4e4af06d28c90e0236432dc79990978a2374d2a0025301b477a39854fc5ed453ab7d7a97784a70c4ad2288f2a2cb931e89a909a1b945c0b8608f7637d3c142337842f10394ca7e1bd838a5007b5d6765fc412d0f81462a29cd6a669f1e7e5bb56f1ad859b4623935df09fdab94b89acdbbef2f339e2655face3e42c9341fd367785aef0e1b97cf30418349b858e7ad25d4b3f72dae0163a841e34c61e90a722dda165aa09aed7b82dfbbf2e1d8cceef7d58a0f22
                  else
                    if c < 6 then
                      0xc89c02266c54a22cda9e15eb04345f95c66e7fbcb55f82c7160beca627353e19882ba584c36e7741c22a85f3456402e8c77de07bcd2abea7531b48d205dcf992d08b75d9df6867a49e88ec581474f1d11c0236b73de4f474b6d223170557b82ef0eec4e7055cdfacd415d59011ebe9ba27de845b2e892998614aaab982b4d170b7071dd64ea62d3b707cb7a2246265955cc40bd0a881412982c68eba3b49dd513c04bc18b900b497cfbadc9a69183e7716e3816b5b8849d5d309a722e2d85de79128e70af59ddf38cdc740ae235ac8d9606388125add14fb0e5c24bf064e6800ef6250dde1e3a732f17337439b
                    else
                      0xd0395ceb29a0706924a092442e61410d95a570c335ea97078a63fb89309679f78be7ba8f478a32a92b52c114ae2796ba42bc2b3027798a41ef0507716d621ca4136f5e1b6368e96298584291d3f970361040611521aec49edb0c291b052641642245eaa5c1eda4c1b2f07bdc0ca107cdf6d2b5de440afdd6145f371451945c1bd1c1952bb542ee4bb08fdddb07b46c498f5ca2ee6851f04cd8b22d4224395c615510d9e9b91fab399d8466ab4321cebccd030f037a8dea6d13cc1c65f09c1e90d65601e1ca9b808dba5960cd9802747f40d0c183aa49641dec0adb8536b1aed2d2c633c26ea16b5a74a8e60886
            else
              if b < 3 then
                if c < 3 then
                  if c < 1 then
                    0xaa6441ac52f769886dc3b000a4c237a22ef7d338626c56e5de880900d0644b8230de377274745b69105ac496b2f0aae98fa193bd6781da0a0edc9a01e54edb794b7cad85ce52306d474b884dc092b291e925686acedd322ac42687ac8c3edcdc5b09863a6c806a8e120ded327d66a40155ae71a633af0de620116ea0f0a5ac7bcc38fee306931dc7be10ec15dbdd3988602404df3bca9e236ceb5dc4c8917c185f0e8b35372a67baa0d94e028e51bdc951d2e64f47066a62269532127c3de7927eb307a356ba807325488a2c5428d1d9919cd5bdf9e9c0e6f0f97a6ec89f78064c9c026ed3c3fc109bb0a9a72c
                  else
                    if c < 2 then
                      0x466c87660ab8d456c086181798686d79ed5bafcd19443cf415b7a963244c46cc3985ee410746721e8d263b6438bd0d05ee7210887db58b4ecc993755c79633cb88b68421c55495e91db97177375cb9f2d081144ebdb95ce2003553c252dbc20271802011f013368af17a158a775d0d048eae174d5924b5750ebc362174f3443b5cb987e438058ccfc6caec790b1242048bb8b3ea70b1dac5e04b52c0d4cb4a4620cd82e2b4d268960dd4467c4e6ab10e12def112d3a7f5426b2bc5e3e263951a7b084e4a51271bb6615f220ed26d9dec3e436c2533d9429724d26eb7b2c6e1766a25c0176098c5e8a6ae9d5c81
                    else
                      0x3e32a6e33b07b4a6facb21e690ae1e8d70329789f5c814b33b12d5eaf08ad0ba6f55a47b9949a15e02ce0deaeb2391f4f117a66da1ec41a820096a941a577a3754c65344e0498dc7f07ad68071e9858c64b0b179eddb2d29e36ef080b1b067ed0ce214e22162236e5c7ccc93b87ef5e177601b97ce56ba092cd396e08950a80339f29deb82c096bedefae22e2aafa6f570e87723cae6a05d2ed6a2b97f63eff00e0186abf0f2d1196db75276baf1cee971185a5dd1e62f7c5e7c6f981c8376df8763141463aacbb1ba782090a1a18d49359ca6dc9cdf0389e9593b2516e2e6bdad2414b5c31dbaa4d1d38b800d
                else
                  if c < 4 then
                    0xe56a5aea03dd3dad0f9215fba5b55090f9191d47f531abf280a08ee3389ee9e1a589ddec590aec94e1f88647c94ce3dd34064177c9b7ec5b80ee03195870d47e62196a79f9ea4208d2b6164170733b9b186ceda182980072084c67568b7a1d199b2cec109f0e66217cdb62e6c0995e8f23553f0065bedb9dd3bc15c01884341f31b35914685bdf069293bfb65f38cb35444c9aa6771022f15369dadd54c8db11f82883351fb9774db2ca69be0c4a9a61f836fecb8dd3deaf6131d79eb3367d525aecc6c71d00bedd2a0507eb414aa8cf1dea93caeb49db8a63ba52a7190e45b582e461532c6c8d3e1a948f536d
                  else
                    if c < 5 then
                      0x4e27d7d8b5c826485bd2ec8c9b25c80bcac7791db5a697c08df815e19c13c0a44344030c1dc9c8a37caac552860898b57d9446d11eed921886af9e91043e749583a62128d86200156df4931f60093f244a94847c50046c48284654e439644374b8eb57a4f45a8b4db2311b811c4b5a6ad994c3419f08a898aa16c127560a82241a6c97843d2f2c9f39bb67746480dc68801906373bdfb1679457917311f31556b466f3cc996eac4b6fcceddcf046655e99aa119b91d52bd37a239581dd067a984cc06e583a73eea7ac4eca59280c236cc7194ba9b689bcf653495dc621d752c097a0fe43205b2b54d72fbbc6c7
                    else
                      0xdf3f06e4b5edaa20c868d5159c7810221c7410406e53940cbf2d6f5cd1d019389944856f149591011631927402d36d247d7a14406450875dca09e3ecc715b6120cd9bc5205d0b2f2c0b7a598f102d1738b35f0d6cf3494af3e11d3c47ae8e4368da17bbc4a1adc81cbc04c37dc0c8957c82512b027ab1f0352eb6060eb5d5653e8b95f3bbea8de68cd9faeff15c72af6c951ce2b60eb150aa80f064b81cdf004c7eaed58e81fcee2152e98485979c635e3e747dede4daeb61cdac788696d65ee30806ab0f817e6ae612a9d23b682b1ac04cd6fa8f8bfbefa5c634840c70a38dc2cd92baa728029685bcd77916a
              else
                if c < 2 then
                  if c < 1 then
                    0xc9bb68d0613aaf2d1b622bf706dda2031edcc4256f8c81b7e446a56a1c45a26302c6fedada9650c71b20c0c9871fb96c44d966b5dd2483b469927c3a12a1005e2772c970900339e3358c47ef03ac1959533566730a5ed54a2bb54f199c82b617dbc8167a90dc6b65b40b20a01d517c42eee639b60376c3de3c7ab30cf5599e0865360d3485666bda624c8ed4595d0a9f684bd2127bc124f6b150f6055d3aaaea1dd20ab5358a7c365a5b4784c7e6aa2387f1c62a64bae4548575d758efe1080f4d7e60c899da078baa52562420f1a83b2094355aa40d40039097b9e6b9dc2e70c42673ebf2d3a3771aaac0a063
                  else
                    0x854aa588a16482f5fbb4bc0c49f5912cd5eb795a268a75a57d4e018c2e2066b2b5a630c96ec37a080cbb16dac7bca3445a80bc94b1ce50844dd0b04fc276ac65b11cd696299f21911ae159d9b5252977a75ea917bd965cbc0b93014c9ed9a2f08985e705be70ce73d368d4da90ad6a68aa93300666817a648b9ef7949ad4cb68791dea327c77ee763146df39911b9c455a40373b57c9497b9b8c9f251d32d9c579a28bc23167b51faf4b8a9b57f13e6998c78e50d6d4cc10971a61aac5a5b0f2386439e076740e790e6655dcc88148de8155c9c98e8cc41a63b866909bad661ca53235de1b862f52987734c931
                else
                  if c < 3 then
                    0xbf4bb00c29488608c68ac13cf3c917438df345674671149b74b9707009fc7fbb1dd0935502d0745e00f71d125e3003a4d986400e696d81f5fa5637a7a645361115d32866f9bc21cd089ef0077c37176e8a2f82893700aed4a3dde016557a19c9d0651fde191196c0737e01e868d5231ed63459d11e306d29a32d6b7370560b6957e5ff15ad33820d31ac90446b7701175d68cfc7425d0dc1b120f11e0ac60c84e53c64f98d8c702b5313a31864440d4a44294e62bee4a4d11ea216d184696545e085979c75f047545cd975c6695453908ee006f4087556ae7950196dabe15229e4dccab230da52a069c844cc31
                  else
                    if c < 4 then
                      0x179795c35a0040a8d7e4801ee496dcc790523737ce3058095c2ca0acb67cb3caac97a0226ede6a99e8e426eb9c66ea7b12d431e8e6d31eabee2634d2969557320054bf437ac00e821dd277511f2b848901d17c18b4ec3bdd335558681d9b8de50b5d0852ca417f01507450690bc9052f3cc2bfc32ca383c04e651c42cec61ddbb6ccedd418272c239cf88b9a7c0813033c38aa5d830825702c5832684b4a0831b0d16f7133f18804e8dcb04e026413835c8068b9bcd4d8121c9566741749dbb30da0e8ce238f2884304030dced76878a9ae7954c118a735d5e550bd5b52f44a2647049df61f0f3bbacda6397a2
                    else
                      0xef6db25ef519ba1a63606f2fdfa67c92a3a1bb5efb98d019160d5d5c023a0b213272c8ae2793ea3b7c759c3bee0f6c5038ea4582415c4a0e172ead2f0ae84434d5df4107637df9735588a538b860248488902e227a4d05ed050ec66d893eddf8644eaaa4c68992281514859fa5a42cd906a02280a18349c9233b0687b5c830900e5612252a44a79c975b7155314d298616eeec44c676b95ca73f37612d96aeacf4cb97acb43424497175488756a721b39db75121038a5e34fd7a75ab62a09883256f035195330dc52dcba5e8d5c06aca750946e852cfa37745d38519198c9ab5a6139b5ea806077b02e8905df3
          else
            if b < 6 then
              if b < 5 then
                if c < 2 then
                  if c < 1 then
                    0xe030c340681422347042058d113180d35d49d2700068312ca313f297c08cc6f7403451e0f2996d4b54231644c8b6e0a0f11189d132cfbdd83a9eeb870852d3adbb1a3df7868446f7c2e00721a98e06c536b970f54a1b540cbe3305e7f9539a612a7c764d2e76418273bfb3c83df5841afa80616139adf12c78fa416ba38cc21926a5f3cd9cd50adde2d4dad962b69e8574c2fbd29ecac620d0bc579d44bce90e2cd614ecc5e73ed86b2a3661ae35203416b86e580e3afc31d4441b5ea995dc9775a04808b48f315c8678f9a5007b4d5dad841f739cc6cdacbfc6f462edb55293f167ae404f5d778faed8a1f114
                  else
                    0x90d1e075ae6319da67c8370787c3e2cc4bfb2548f1ed4a653d0101a8beae8a20935e334a6a99f00ac0ba44b7e0f3b9e39351cd59ed41653ad8a0a58383230420320285166f0ecd20539aaf23519d8cbe801143432244b209545496428d064c841af31f7f047c66710f1c016c02fe4ec33474388ef8465b0dc80b43ddee023508acbdae10ef49a83c70b7e72859b9896de8d8710f9e31e3a88613aae775747c950b5c760947d725dbaf734c66f7ec3d8c127b0bdf32b405a675f6c9f07cb0abbb065e5f8d70f678346de3688035b6737eb4cc0f353945c62ec80303af1aaff192c040b59a76cdcc8f1824cf0a91
                else
                  if c < 3 then
                    0x60604c54ca04a2aa90c1e1c4a886c8031ce89dc4a9bd5d2f05a26bece0d28f515eb7a902543092cd13abc88ddfe78d6c0a61e69497c3d670d7acb826292cc2c153c3de67c724bf12a46bacc7325f0eac56318dd68e72e990d6bb54264b208a946830c9aac608d016e089e233e25dad83693bc6fc1d5227132a221ab975ad502c1355cd5cdf212db781339c1e9679148e124e569408b1054871ed50e7e25552a92c27481b56974405cb7c6b78fc97618976d97635daadd341dbb03bb16f7d6be3a547396d378fe322d1e4babae56e071780c54b93aa44708f02c086b5c2f1222a5fec9156a0c8c2ba20d5934f01
                  else
                    0x305ecf401689be59f7a617d0db8e8330d7b15acdf394f962eb321fc2554abb6654360f39b01b22a5467ca071471f71ca9149de93bd1e503184a00854dbca24d872884e815e35c69975631e02d42dc4e56138ebe608189f5695581250d385f230511a5b4874d0a703c39bbdc4b46611a5e62f2eb833cb4deee65e5dd095f6dd34b36f879c06c8a06c4e1b910738473d72ebcb93cabaaee5e0a4ce73f5eaacb7dbcba0ccf8f4140327c6da2ee966900a4a779b9369d54a441f87564d521be082f9abc90f2248ad73555417676d117bb9bd92435b40caf271904430c441564f157bc52a6a27542d06790ab44f4613
              else
                if c < 1 then
                  0x3c51111c8cb8c2ae95dd812475ec9bb1e768b598d5337b3a347857d53b2d80548fdbba461270d73f08158f82ab0f01ebb3442ab361494ef3f95e7532ad8bada149344030df95ccc268f4f8de6d765514c4d8f5ccf39ab7ef0b469e6a58b54519e3840749b9c9021380c33c7bdd7e21b5b09c258f1810aefae5f94471587b8abd11da1ba8dd79456c6db5b1bb8f4d00ca78f71942a9e7a666b2c4151553b89a8d8a9c8f6a38f152648ecbc52f63e39f6d5636db65b5fa23cf9940cc61f6db861ce6910678640e0dc8a20111da639512ec7f0c7ba71841e6799c168d67359d95d65a161d07857d9146d2fb0448c5
                else
                  if c < 2 then
                    0x8b3ba7a567068ef21a68566f25c44a00854d077a394a8dc20e46b4d2d6c84bc9d780f85c7188dfdf3c04e5d0545e35072d98969e5a9c92c24a16de962576a53167efbad82c3cb1e76c29d375526623538e26db167e495ce3885cc845fa9316e4d659c0a0382cdec4abe945182c0ae9039c37cf0632d450ad09e011b13476b099a89445d46598b8dd66a1728d320ac0bb866472e7c2635b89a9cbb76fc0742068f75f567c46d6b4b231521fadb8092a4a13882479ec23c23202ed903db41101ad655aee483556ec45c51d801c4d9000095538ad61415a481f5ceb5cee779b60f9a9d347150cc841de572690f31b
                  else
                    0x36d4e18713d4d1b5c03a84167f948d03260ee8dd8ad60e30c477b258def04a8bf73459dc6b8d68a53df14d95106e3780c6fae4df162bde412914041b76f58f8ceaf113cd08698cb79b84d9561c4d98c4a8107b206a67b67cb48019f6b93549ccd04a73647185bd7a473749b73ae7a5900cc01664511b519ceddd0606bcf3af0741dda1a4c408b3d78b55d839d122f063cca4aa101cac24cdcba076de18d85474e235e9940e3c10f790b3ac14e778405b0eec37dd48e0c19b453812ce63c9d864719463414c638f37dae7bcf21555de3d0b145cba6c6c4ac3273a63b443f922c14de63cc7a35bd982bb90ae34aa
            else
              if b < 7 then
                if c < 1 then
                  0x5d3760bce15048f08482eae07e442305e6600e73ab2a8e5eec405edd7a334f34bb6322306161b1358dc5ad9bde8c53a27609de389a23a8c033aa6b13ceff3c1baaaf710284ab0c9ca872a7f1585aa4fba2824401a5230f843b48901c80d3b8f9b91072b52b3285fa7ad6e3e36cc62fb6de8c08918e2cf038ef63099d0cc04cf04e1fa7b96f04a1dc22e69034b90d717c42b89de4368f6f5647ab8e9c19d66a2c0dba31fbf637bb292d0b0fe27824afb06dbe15afeb37707f7d11b2bcac3ee3b5d627e044984face39fa6e904e099a28497c8ab5930b9ca1c5d62a2852422af292d775eba74e1cc59b685d21243
                else
                  0x79f6e2460ef5655be5d48092d18b557b2094d6e235543cd649e5418c204e7e9e3ac385c50f201fdb91a08f09991221195de1300998d17e21c84989449ba41796a572ad77fa3ba44756b666b80217681d1ca62e776dac3cccee53953990cf2eb2a25e2c6b9ba6e2f1ced99cdf42a0c306085d02415e430ad5867988d9d0dc8c4a2b19ff17044911b8d6fbcc6c6cc0f1358d2a55e71b13aea77c1a927c597ee1a70d349658e13468862eab5d9b25eb76c9b234f8513e058cc823cc4bc0c421185c815605300f2b65605b5a341add16e5a6a35dd955c4e2615500a66d4de550b095cbeca99c4ae9d1a0040db7a0ed
              else
                0x7f8bdacd86d86b493401db1015670738f5f62057bab028af10fde03bb51d8375e11a17616c1070bf4919e711de1da26867435c3fb644d090d36f518831e9f0c28c3cc1d133a5cc50925669cc1038756e4548d1596b8be014cec4c02c4285acef27c80bdde7b24dbb652420460df4344d5c1569d8d88033ab9606a4527de7ecca008e8593c1f0d8b0a267738c2faafb2a9b2f3aa88d3bcac6e494c63c46ca8bcf1ec7d6b2163610e7b2f7d8110c7b5ad44a13514951b5d9e34b0d8c27c545424782cbb8901b280321ec2ef840d7a529ef1d2d8d0b76cf259b1c5aefa38e40350060d7461b56a8c12f93b6e2180e
  else
    if a < 20 then
      if a < 18 then
        if b < 3 then
          if b < 1 then
            if c < 3 then
              if c < 1 then
                0x33b140262958b8bd9f7957d96d2462c25bae8697f6b608936c945804dc6120c3b3beddb075fb7714dc996cbb806dc9cf1d3491c37b2e012d0e04009729ac7abe23474ba056c7169ce9bada60acf766c9653525243f0bcd448924096a8c4bc1e96ab947ce679416d29c586923bf716b8b61cd32f673dafaa046948cc448dba448e21687a1ca6b77d11eedae24447a1e90c74d6705919a9f5e8bcaef0a46b4dc0df6f768ca704d710fac4af8f0ccd3ea44acf1746bda7b343242a27eaa0572c01cc249059310556d7e9890f66a4fc23711f3652507a9405d85c56d293c1964d3094b345151a0164dedccd911d155
              else
                if c < 2 then
                  0xf2912a4d365381e45b6877b7588872a621439df7e4e6e5b0366f0545f44e830020b99d33a1fb61ab2066d3ba1a3880dfb76d9fcdc1701a7eda748629f3594804cd862ec0282c8e44c67c39d8caadc4d9b3672d909d46262193530b3b189dc42729df249c25b45349d83bbe4a5b8dc0a2094c171a20bca25ab1e85cea815e571dea792779b82f25bbb14de63e1a6a151d0dd9d3c17806efbaf8962010bc640eb5be56c4192b0c9c01db9a9dbcce6be8634b50ce03cb12857152b0347390a55381151bace0c04db4c791e37aea2646fa7d0c6a0f302a95d228ab2845758c276326f8e99803b87f0cce79eb6a02db
                else
                  0xeaa2ca2b4c5445fc2bce5b4bb37236f2a08bcf4c58dc1006133a89696a3c076023dc1b429a82801c8a8c5ed85984e581772dbca591e6913a6e3dec0cbf747bb986b8d2a69d8a8da5de4e99b6b8345ef3e50c15fc2f155a4cb34724477bf0e8d376a25115fcb15c2b50a54df6df3d22549a7c7588fa96b7c4cf11e84043641cf7702ceeed15ee8bc58364a5e9cccf714ec1daeed0d4a843ca6619c8b41d47a6465a909c6a0851c38210d21c9753e3dc41eaa34cd6d89321bb9583606a075c95f69164f432d3a09128424914c98c4d898b5a98dcf7c5a5152cd44e9bd95d1d51e334f03a72b480cde38b54c8295b
            else
              if c < 5 then
                if c < 4 then
                  0x6b426420828078f1a50a515f4adb19d3156574144bf2f8d9411b84f0b896d71a18d54ede4919785148886375a2dbc74fb6498201b674c93da44a11789545d3ce9e77a9c9197cd8ab789b2aa900c47965fa0c5f277bca4ac2e9e721b8e2ed1b47a9b9afbe375cd44ee2227752836ed3ce80d6d3a6fa2766031c1bdc8c97f862a826e369c4f025b26142d5df836f56c492126de9c03c6799ccb6a2db35ad0f24e8e5a511549c48d9f1ce721c79fbaaa64efcec47e70d189bf3a10e2ac64e2f5a9c0106d94f88f6e9f0086bc3c51120c6f062085dec5d5f61cd2dfb2fda0cb8b4fe42879ea4a291abae9758e7a3c5
                else
                  0xb2958c7e48782df4164606900320cca2cc0af023d7544da946581c6c33696613ccf2f59fe47cad4785add47edae68b808c2a39dfb83bf265ed9faa75c07d34009031965b31a7592449f71209d6c48e2c74638673389ed7390195d9fdaf01c9350b06778c31a36c949ed3b6b66187dd2f956d04eea9dcc129111794cc3672d62853e424b92de19e32c09a3a2007a84869ea0b9092f42aacea06e22e898229aea74115cb604269741ea5c32cef66459783eeb6859e4c09220f849edddcc666fce73d602aad9ce6da9d7aae3d0593993c02090c9dc394ac6c765455d710a0b5235b28943304c9198ee1988b6da050
              else
                if c < 6 then
                  0x9d6778aad94695279c520301719af78925a3389cd6091bc138404849b404ed7848e35bca2cbc5295b93bd022f6c1155b847e1fd8968d7caa81130b3cdfc39ede50b7c40d2868a213f2a113661e1042f5f1e0412f611c910eb9a1150b8c12893a110af8bf66af3ae62bb0d5b90a7aae3f100569e963e0e0db8c3e903d7c5cb4a0b6ac78d0a29640d66365aeb0cd1aec28063bddb06835b23c4d9fba8d50516dc3c875729ccaeda59da8ad2f9177368a2990bc2439dc3c6965733979f56d250690273b5f50e47a12f904328948e521c2dd23e281b122e7b8847ad2782713acddc185e978d62558e24df77b0dc318
                else
                  0xd6eea70c339182bec5d1078942fbb2a2c94c4309434782013435c8e0969f4e44807ba65604ba8a69bddf95ebcb3b5f0e251a704eb800e3a29e0877f83742553dd72fe6de2ea56df4dde2d30aa4c87d4879c4dad3e2a8cd8b3d62bc8e0c2f337432fb2d2c886f025edf4f52464ed0abbe79677d31d50074215d2b1e8062de44b6b0d37a4bbe7d8fc19b79cf2bc2e6ab9e3c442c29a78ef271904028152d8c4bdaf142ac98f61f8556633d5b5179edc4cf383b0002e06d739d15487e99e3d21f2391dbd6d1ad74eb5e696405937a26f547a3dac29e26485d7a98762d6bb22e1b0c3083b2482e4b3a44955ecc1be6
          else
            if b < 2 then
              if c < 3 then
                if c < 1 then
                  0x7969381021549a35a4b55afacbb203f02addd802a3b537e515186c98ebe136a9f21249eb3c36833143c600f7f5a5532ed7c4dabb63fc08ed6340c8961d88a5aed7433cb19f7ccb04c6f2c15f6e0c2b930c1675a7c45425c71ab491f74b58e8ee7a4bc7c903eb30c92a3c18e18050b2a6e7e362e344cc9c1a241b81e6e0f2d1358ab71de939392d7dba5f39005bb136a36853afca490d5973eb2c1717df730e72f898369be9ca9cd32311262e1ccec6ec1f5f5b770afcd6ced5602410117181d523568e1277493df29c3af4a0c326dbe576cb42cd0ea8ac761e6b0fe1e6d38798ce3bba455f7dcf619cc205da62
                else
                  if c < 2 then
                    0x3b519725a15444b8c8e603463bb29c56c1a8845a8fa76e47396927531d4679149ac16b671dc943a10721e881afd7bb75572a3caf8db714ed93a87f2cda33203181f719ddb8c442d0a35815a62510351a4be4645936c4d8baecc74820a629075f35059bd2f1c332dea0539d11b5a24512578872dd641800742e8bc67f30e560149a8e73ddbc196c559905a894c6a9eae028eb5101ed21283aca92e1c27758c432db256e6c7aa1c500f16c274c8cd6f286cced04c5890cde157b0b1d81734e7ca467895ad68eeb6e0dc56dea72beec41a5ad6bc89eed20f2deb2f5025e3a18531282157ebaee4c375ca33737bda6
                  else
                    0x11ca2a38a5eb964428c3894c62e70a9a516599b8e825a4f9c5448f498024a14b778abd09c809b3d546307f8066d6239c4625484dc72822d5c151b00d16529d476b5a009ddb21541cc8c24fadfa036f3c9f56d18570ae267d2220a30bd2cbc2a3b868ce40ed93a4b3f3bb8f1641871bd2a9b63604383c10c871517632a6f49569140b1c875e33fc5fc9ee83085909cb800372b766ad07ba02b293a587a4a95285f2d43b591807462f0c76afb2f8e5d0e7e5eb565b287b356e6b8fbfc4936a37daaa5d1845954e3d418ed4104d4d5b4e0a6b5ac995b0bee5ab4ad2b1c976d065576e48d88f3b01374ac1da5e8652
              else
                if c < 4 then
                  0x6059672387d844bba434e1d1495994a1d5bc2601ce95216be5a99d9d1670dad69d0623ce6a3636b63128d549808354f522f45031d11b9c22fc06d3586f426e8c76ad52f58b43a4ea9dfe355876ea780152d664b2c066e07ea0c81d029cd140b2501a02a9f3f73113ee3913eb0f0de9878f180630185497a1a1aa5e9652b64147eb2104f41b15725deb02e524af9ebcfa3cc92227c35286b94e11abed2dfd295ac91947c9d3e11587911e44205b08929064566e80e34438cf76639cb0097afc7161440c9062f553cd613a026c627b5a42ec1145f9f29d1a3be103fad793f2d9f575c8449386651e66bbb141d6a1
                else
                  if c < 5 then
                    0xac256f127cfb853571933b91b752f6650b36b7b46ddbc7c8d1bb6f489cdc51d9a2a52bd93ae8a76b0f2b667a577b028f1219781a9de201406c89e68e756852a8e4ef1095bb4cbe71e0cd7c6fb3f53235c56674c5c1f63c50acb24ab2c334b84b0534cdb87461d76b6fbcf531dccdb3d63aebc8b57a7422b80c011f58001eb5e89ce75e4c76da1d5fce0542859c761a88228b0b2130f3719b332a536de6b9b7f25a437863cb38e83801862460ec50ba961ad953ec29dc77f0a0f0500d1bc913011d5c242636284063db699281e89e90e756a33e0827e6644c2a09c008b55b09d0ec2cfe91650c5f0d93760f3008
                  else
                    0x668de489651ec37a8d49aa973c116f3b49fc30802e112e932ca6ba41ff1fa592f63bbac9d9730218b6e0eeb5a0c6184e008be310d497f07b9a5431b212f1246b8d563265c04b845d31f8068b446ccb5c020c8990877a60b67ea42eef328af423e42c90ce90c11643049ac2770137289a760c5c2b78c6f29051331a9206ef8f3124cd581ef3a67cc52b6ec5ca85e5b3226333e951a69ca56e517d509e220f2d9aaeb328cc81d026e99f2da9164290ae51d6cb38b56db96fceed5a38442fbc41af05b579280e5c496f0fa6c9c681b629957dfb4ca340af3397af2d86cf94534900ec1ea846c80d907c65de1d4ae2
            else
              if c < 2 then
                if c < 1 then
                  0x5685bbe1d4b4c881ccef621d6387a933aa89146055c8f975dc8f06828651e43bb485e771eb99449f7daaa77f2e6fac0daa1e71b90b00bab9905b085259920768ea506240827d7d750f28452aa5586a5171478ce0ee00a3bc77d36e1ad451ebe4ec43117b51cbd55b8491f8ad7713b5b00a76c0e07ad36b9e678cfc608259c8860d2c7329e995dd17959408088b6797e8923390c802ab5aa4749c83596dbbf11703df346af4b5f427e728567cbc74f0367b7e34c9cef599c312230d0d8020b723098072765e953e566d4e67501360ae716319dae8967ad65dca67995cf94f3aa1347311a9ac8b73bd148df0402f
                else
                  0xcfa42e63ad18ed1add68cda3ab21739ae3337b902588801d805dd7496e2f856eae858a4b176ee3bd496a434ed8e2c5f010f4cf6e67658046009a651013aa3694197c45e19592c756674e388978cb35f1a8510efaa4d0a69950d8932367b6561263ab4a2fce84936858758d699e8c0b287d355356f74632370dbcdad85a824fa25d28a11feb53da17bb86e51d93bdcece6aa35ddd998f35fc7a2aeef29775908ee091970aea0861449e6713a8cd09c55e804a5c9c41505569c2f5681dcb5e880aa6f58078015573bb536492ee6a7e477f54da6c79a38cb7d22e9c3026b7afbe2cb942458c0eeef1bec8564a2b97
              else
                if c < 3 then
                  0x19b2173dd17c9e4854a72e199ec20e212b9cc5eb8ca0a7724f999ee33c5899b2d68fa4b1059429afa699efbdad426ee6b8007265fbac85081431bbb3afcd6d073b0f6cff18127b4fe1d95762f0644e35ed7c2eb66943a6a996c4156b1656d630e267177a521259a38f993d17f1fc6b1b514e8cc751cf72f73d756ca456ced0b958e060db69254ed4c18f8d935d5441ecbb79943982313cd49c8339427aa2408ae89ca01c44806e0a3067ad81e7ba9efe42c674ee71a607272b42ecf17164f6f2d9bbb564439c1b9ae2d4ade15e40e5a6739a87239738c0474b4d8c815086dc91a5e58d13513234c6deefda2120
                else
                  if c < 4 then
                    0x497830ce87afd037ad112e85d18c2e6cda273a132702cddb4b25ae030e2a3df83c9c40a3d25c16d67025ee928f9fad43b6c26bc53792824afcd9992b38081aeec196b4c8ce307a5302fcaedfa3a81552c1e8a8f2bb7cb16f652ed511002fc2df0b145474cbe89d6e7ad9231595b7452b8a71b87b18ca17685c26c39f22a13f2789a376b5594702e08d8be5d5815bc2ad5af37774d067ab751571c2702f722eda47979b64f2b0e502f39a8b51cb503218d2d84544a7779097b577eb1377b327f12623dc628e8ff27d6bf277abb7ba8d09a29672e82fb56256313cf100b114d9050a83869741e51154dbe0545cef
                  else
                    0xe48b8c87680c79f00a567a8899605ae6b32e4ac66ed68a504333739ac8d5dea5210814b53ceba08010b50604f581da1e45ebd69eb13b4d45536a1ed493512075ce83eba1ec74694916174b57ba5a96d67bc332cda47eaad32c18ced1ea21ea4b0c167c3ac25da2c00cb216e32027f2c8ec99aee4c6679c714279312ee76ae2e6f186aaf8121886389964954cc8ef6ec91d4d4f5b63c070b7f8ee20b686d0d872c7d1794582abbd305cb5f43df0c8d7c647c569dd9b0ac4c1b45be8d4856555aee208ea3f821285352c70bc067e30cc8657bbc1d6e50b86f3d2dd8a648aa3def1d901d12d34169954320b1259cd
        else
          if b < 5 then
            if b < 4 then
              if c < 2 then
                if c < 1 then
                  0xddc6a5f1fb776033372a668b27aaeb10472ac372678a32de454efc0ab4150afdc19655816c9c61e5dbc57f4a8e60279c09d85849b10e9ac3b0c790ea1855684f12488b6e4f60a73b6a302faf43374e9e32a2ad12cfad55790769d0a15a00d9215e58ba02144715a9ccea0e88b35c2951dcb7f333867dab444c208a457eaa621469626970dac62424de6b75f6b4bfb04cd384de9324e9e32cdca4c011b8c79839c418bd7aedd37675042748b8e69ee1c9b6519aca30c5f1af7704438da942cd70de3aa3af2ddbcf024aa4eb19e28f3032e6693339c23126eed1d0efb3c8187bba8ebafb61825dcc9d4777b6d3e5
                else
                  0xb85b4e2eea3598fbc07747b7a2160621de468c0c050a31a11d5703ad08445f6a240da103029d48cb9f33e1c7152fad0596701f12baada50ab7193e39dd46f44b96984e5a5fc4db0c91e51ba91c93d6d35163ba3a00720209085998eea703093881fa8a45ac92097486ca5d9f10945f1518a1dd9d07da733cd1296d79e4232898bb4d3e8ac12d19596af6b04103b88c9073a4d2e94a4ce0110e62e225c542d4d522aa40f50cd56e6fa8660282ce2582448aef328e37a3309b229c146667608ae9928264a226926496c74afa624f2a066a23e0e67c1e68ead268f3668e184974b976c638a589dbee5660f9c0fd71
              else
                if c < 3 then
                  0xd491a41db38b8480938fa81f72abdeb4ac000d79e821e3e8a20c4db0d292476b21181d8cc6652fb2945ea70e7c40728b718a21a809bb2513a87cf00127bee214dcf2954dd71eabefba2620e8fb94020d64e6cd8e064d500ee3d406bd571a22c79a602e8aa2a37839d1ddfcd3cdda42b8c8333189c626371cd246df983141e47c22e77d11017187f17ea95b7c22a9d5b7e082a59c91b743aabb65c8d1aa2d7c6b356e1eb6879b3b0985bc8e4acc5fc3cf3c74b2205b3b7a5c84102575f39d62f303c239ba01b4e02a4d29bd44a2cbdcd48bcd007c3a3bb994b27247d45a0cb885e4406880117a022a462e2fb502
                else
                  0x91e3629df891e2be61e8624925c4a5ed0d367aa083973d3ccb3056db06072cfca7a037c2b84a0548d2a7e6a283b637e43b461e3f57987d0a5f426d4ad10120b478ad841bdf4c189a686f38d68e8cf196e4ada144e542e1aec8f2c227b043592d9f04f3842cd67a94da0b0e59e55014adede7b004357fc3e8175ba3c6def70aec4299e76e569721450897b7ba59ac160fa2706d2b82c3e0bb9e7c50a51678f73562dcf044c38ac1fcbe07aff260120951a4b25d41476bfcbadbb8978b8ca87b95e8da57dbb52c3b0c20bd51dc6f2edc239a82c684b8563abac411c3df89529017b74eb01fe316514563641d82c4
            else
              if c < 1 then
                0x47347c7933275d3e26a541056b53e29ccc7ad4ba42e0678e1ee67bb4632731b52951ca817ed2d63c9141867d112367f05291128484f336d5d099a4b865992c649b5c57c8ea49028cdbc76c7734b48eeb574d8ae474254c5185b58ea5f0ae61e1026da75e1c9c11de27883b2767ba4c52bd76c148a4e9818a86e7e519d5b3a2c16f0275964b0cee28b77120b91a2490d43a35227b82df5d34b82449ed857cceadc970b7cf0983ae412a13cf2884a27400b9775eef7c018c42295f9f67b1805645e8b8228b9bab57320c6e768e4ba24a7dd729d88d111f9f344ce148bce0b0eaf0391f033465e5e9bf05cd40c01e
              else
                if c < 2 then
                  0x3355abde3105d23f0c2786846f338e09351ba5567682417510575f3148e4191509a99f028334c804250ca6c8b8d309e61d813959738f51547125c1a4dd42eae40080d6432993182d561734e124c2087ec66cf98ac04eb7b210df4c24c88ae1b508493865c8327b640ce4349b197adc684db7d422d068a2b84bb126548827c08078d004b346fa76b0605feea9e3e6092497510d001a55af9de6db11a191d9a50fb001534da8eca08fd6e66b7ce60560b2415c8838df812cf065ccad61e346d073e1487c75bc5b91a444e23f10b932e908640e511d567912d8c18d8a6d90d357ad6b99f2e3992d00cafa311cae6a
                else
                  0xb3004a615cede3b2e353c2d3d190e65f0115b3a0466f8aa9ab98ee28c4f49f3dc3961e2f030f3428e800ba4781c3952d3c82a38011d3d2655ddcd6fdd8caa066f368495fb1f594717a8926ba51c483e989b7ede258482a66b80556b8c420bb3ed74592905c49296e09309974164064aeca98f3a4a76d214064134300d30398d00e5fe85cde2953dbb7736e9464e642a67a50c77b1a71e7001be0df0ad8de4a5e558bef0f4723a35ab16a9a52e626d5c4335f51da319b9bf8746961aca59bf3b5c3025eb08049ed36ddf3e25882bb9459b51ed0c417617a9e15ada94c522cc8cc2ee163a3ec5d47f36f275ea9c
          else
            if b < 6 then
              if c < 1 then
                0x6fba2186930cab25117735c7a8af3a562569b8146b05206fb119c64791141eae55ed8bbcb373f6e8bbe0e41cec3191deedb4d05329b7a3092ba9ce3b4f4caa5609103bc41c5e2eeb7c429e0fb56ea740c09225d51cec793afcda79367cdfa3d51db239be69840a8c707c7490d9ba0e7df74be2f96015ea7684146f01792c0f328678bc03575b64cd33e4313817aed8cf0f7ac6aab5c439c56275664f9854908789a464b9c988225fab5ddf5281a165832f6cd5da91c2b570f2092db82695422c19c2064ae1261b282fd172d49cd0f15e4b6c255f1f0660de9077413e3612e93876df744a3f816f058d5e67333b
              else
                0x31af70d6a67770d3221fab1d7566a6cd0a05fa029329cb095353c7cbc8abc979dd9690adc9277984b82031b79e3169c1d12895afb4e39e8e76237ccbe4678c44af66ba7cc0ecc50e72852d17a1539a4188c83926887b6b49331b18e2da080f708374a9cacf379d4da3d6c52103a58ad31791b7e8b1f24b878b6000a303a6cc698c66162656836e4274f987e4ca38db4d74b055a1af8c56c8f1b01c19678e52bc63b4aad2990d64ff05db480aa55cd83792de0f875e78f8d7910d8484e6c2bc94a76971d33ca6e5ed56fb5345a1df25d24b353088a8052e151b5908d8e0fca9c3448c60b505373c9073299836d
            else
              0x1b57a071b70aedd1192f7a313b64213fa3a6d06d56df5e1921e067b509e8dda76660d4b56b54b8a8998b6ad3d0dec5e44ad815666002958633d2c5840b4538afa8afbe8b329cd008a5228e028566784ec8710c903a290adcc4df1e38693a9e845d90d6524d54e4b1822c3be32692e203276c4c948e2c8d871305433a410787014c0873b934ca375f6d13e21412ed64b971ea4b1116aee53c37260652570a73bb20ab34682f3a8d1bc5746cdf792c6f244cb79a4175a92a2111302288fc3daad002c3f18de2852904d93064c1ed9ee871e5326eedca8f0b417dd0204009949910645f41c1df55af22d526db2386
      else
        if a < 19 then
          if b < 3 then
            if b < 1 then
              if c < 3 then
                if c < 1 then
                  0x227ae9558bc9870c5b2f92b949a3ef1e4a182d2a5d518512628aeb2d71d38cbad5a50b91298c2fce947979e55074f4f35e4a4b1502dc6f5ce8cf8373a47365c533b76b3aa56a364700bb084041dc74e6d1162de2795aac684f214f86cf193aa499155aa5411bb5eb20b16d587f16e3905c3c992b938e4c5c300e225ccbd6ce25120cec7094ba7c430580410ccf50675664780993b19b76b4a225660159e7a48e366d73a022ca46a4e67ec840175e1d44467d9033e44d238c6d4bd50ea35822b8891e5a94fb2f72855ce341fc7d0bfa1ac8e24a76ca67c79ab971a41d52d764e5ccf09da340b348dfccf87941e1
                else
                  if c < 2 then
                    0xdbc0866b22752ba5287f84ca655501167ea94c8a4326354add58d027c1c348975cb5104369fe375f7d7ca875237ee62018ac3b341f17a2bd9d0f15caf310dd46232b0e1df25413dce423483bba22ceedc2f160633114f6b58b33504b901d7eab5c009029a129adae4eea40009ed52671e59160f73cab8721bb189c86bac610ce1460a4129e9145415a9bbc0da815b6caf39ec3f25471c398e0065e0e92124a1cd0f63e6849d6ac9356baf96e439608070f8c56b077c8503c308cb86c00cc0b8d0dbe06738d9525dbb91cfa64616878aece9fb1d38b5872c1c24b703fab712f91b9e199ec7453fcd5ae21c9b82b
                  else
                    0x48b34b609ec8718902819201796b745ed4999ed6763ca45ed37d5fc2417b4a3da77ef2fa901478ae36390797f98e02ee282ba928bb96ab3329b5c7a50a16eb43bc4fe7915dbf5401f0ae5e9464dfea984cec44f64a98cc57742708154c28d8a51cf1f977531e92d3b1b319d36cb90842b51e3b92a441b29f4ca23cea01f63c3c8707b1802f908734c7c30c87c58349f78e83c88067a31a706556a464102a1072daad563ea21d40e09583087e8e4f1045dfda38933926abb3c3f98ab7fc1d500fe3bf223520346bba322d0b1f1ae9e544b968694cb9b73e86b764fc9850d6f1478896e04a180011dfc6cf351116
              else
                if c < 4 then
                  0x4e3336ad0e04f1a3426d17da22c39710d7dd505a8aad4e4b8d9a482c52f72e3e1fa9c1dcec22db6f986cdc5e964cc6ba2035b09e9988b22350a7212c8078c6cb2f0717aaa42b3754692a8d375a4d0c4b7248648aef94a301320d7b594a4577a379f5db629207db4556820b8f517c4e54fdde055d86678cc7ad02ba54808c703de315786d88a169137206c2636b4996fc570529a7c01b45bb5e1e4b8f3e4f3a87350857bb78336161958815a154ac654e9e10b9419a28367201ef4e1356be976b9d9843421b57967ca4ae24094035d3de085d6788235525af6cc8e8b6121b176bf42edd95d72dd59c8b22986ed0
                else
                  if c < 5 then
                    0x61b4eba1f488a0c6187daee2724380cd6ac3570a0362017b93282eb68d0462a10844578741e521de0a7caabc2a39f61b29a32e1ece4c0552573eda6e14382099bcdf7e384609bce820ee05a6292dc5dc8d3130f6e6c0b5ae3e5c3148e2b214d1afa9d46e845245f2b625ca1f0e3e2c3bb5dcd8cc887800373a7e127e4b850caeef21f57222ddb4cb5ab9ce56ea9b1bed0fcc092e7f17d510a9061b38a6c32c8173c389091159f639d91cb462d491384933aedcb7e8141fd067ed530e8f5da580b5a4387f1ca7a4e2593b82c58814c5b0dd74b724395abe5d024dc655739f7ad852e82b8b168986a739e67dc0f4
                  else
                    0xeeedb40754ebaa165a6328264f91d35834f1856dbb4464b19ed825eec8d2d597b552e21bde175e21e7d8b053b5c9fc003e63d1a282fc89d10c17c262a4fcda7c596e02c389564c6065d66c0923cbf16488ca8d8646f342c071958dca778da80bd81d270695e46f829f9817a6bd7405088a6705cec48721dc86859204136c398712973537d17f1566e6ad6629261fc1fcacbdd0c59c059e2d4eb380660fbb044462d0949638b6aec0ac44c78097b88b04ef6a1ac8bed15890996b6613573eaf004f23eeda8632aa47145192c862646033863aa2771b2eca6eb53331b6d0af497a9a80a36828539b71226eb9ba88
            else
              if b < 2 then
                if c < 2 then
                  if c < 1 then
                    0xae7105ea6a6693b096d8f1aaa2a679e448388d0d95394288184add9da95bd3f0f309dc80048f839a95ab246461c718db6c02de0bb657ea5d2deae2985707a78013b44e0d2bc83a64260b6e024cb8da994376bd0b7b5ea79f28a5744fbaf1596ea43aed94d2a8704cf0d4c1ae46dcb2eda2ca4d38b540368a9e86e2d1ad414405ba4a0ac6dd8f6eb4b3172448c2f7ca78e61ee41d10177b16ad141252e39ef40848e0324a915528236805e9840b52d9786f2086249ba8d58fc4e0b929b5633fc4774a5861ac8cd87f22f36abd947b5c3c6ba05687297961a18cb80cba21c3c1f2837b95d31e16220111d1a9f09
                  else
                    0xcef79d1145e3acb144531f3becc4a822e40567a42e6c1a022b909c62280014f1276c3deac031195d83b21d7c152746025a7265be99c04323f1dc3bc68c08ba298b8be14c7c5b50d41dece96ec18a90d5e5cac83422d3b8c844c31826bc2bcf1b7c49e577cea16d68f890bea829dd8106b3bc9eeef6d6a5508e9c3bec930363b2ce7ef017d80e3798c07b0ac64944a91488dbf9067dd53bab9341d61223258159b2baca888f2a5dc2e9b962bba6ee52bac43528da5779a2461c44b3b9e85422941f9c5c0f822bca92e190778116ce91c7481e3c4f297e1dd5ca69922134a9cf5d55754e94d8036a053753c326ef
                else
                  if c < 3 then
                    0x4224ac8312b2035e3c41896429c1499e78a55da6bb046d879c597a170a06cd0bd824849cc79bd46360735a32a3a645499864dfb9eb29abb08d61f2105f4b55c6de20084d1d1ad8948359a8c99d98a8941c7a54096758c08f6dcec54da649d6a06395e62606892fad00041de4d1943484c0839089f8ef51df3750cf8b441d4eef3114cef865c152be15271253324f8814ac452b3b8ba9691d64b4a47ade43ac3a8a3305ea41b73d35881260aaf146b34425ef47c8a36ac2c08a47d31905439458ede0c8d4b263175d40455ca066b56de2ac7ac4f8f215dcb3c9d553ea4bb0a6dbc3c991e620a7fa14c0c2566d98
                  else
                    if c < 4 then
                      0xba2811393ac03629f1916c6b6f00658ed219cdeb3c73a3e2b19b5fe0481de1f8e30f7ed20959f7ec686abb2a6e2f564b2077ad58ddcb15fb782f93034d9e181235caf321e3b6375e706466e4df1f0f2c1e32461872d039eb9585c5ad970047d38e82969c3702370a1c8b286fe107eb51d670a6a1002d7dd45d26393f5929120e109e35d5151764cadb30db7dc73eb43616b0e014ae4172ef306ee8b35a283601ec00e1a6551715fc6a04ef4034d8ae274cd7b1a0185484df81eb44b0cb962bea524cde538804b485e49ae6c4bcd18b06ff36001a36d68b785ef238c59889b41cec4c8a6659e281955e1b3ceee5
                    else
                      0xa446e44c4b029591470fb11ac0d44d094c7b0e18c565eac9acd959c205738977f57a08e464cc9a2693cd335f0e569cd74d574764f514ed57a5df14ce6bbbb19f2e9b2178f817aa45212e85da4f1271b818533704bb3e6a5dfee30791899d8aea4f95aca6c627ad5e5175f17525984b82e00dc175679a373945bcb476c773c47b1829c45c98e96f213ee952bb06346234a9ea58de721ed0c31e9234ee6e3bc8b2537940735a89eb89e997541d88cd020905ae774c67092148ceca9e92b410044b6a48f73ee7012609a262d619dd56f01a1a8b1daa92631e54da086b306e6e38c9753f370e2a31767b5a09d587cf
              else
                if c < 2 then
                  if c < 1 then
                    0x94f96824fed35717b5d4859ba66597ab2d965f954dc5d8a41c09b96d4b5230c0365c707792e4e2e0a1ecbc0ecef144238c1080a8d3706ac1f4b2b8144874c8cabd6b2fc773157d548ba3318b50f98a788c2a8dec59243bc908dee44db6157ba17cf38bb509376e0b50d11ab5d424410eeb0b68e0a7c927a362b937bae1f9f0aef8cd5c5f8a8d673c72f05d1b514cbbb17c670dadb39581e08e9e3e557b3eaa13ba0caab9bcb865b79118d9242cc49f2922e6a8dbbc44e9cf35a09468828d8a95738ced7d1329326b0f61bb5db62c9541484fc712276693d6f3077277a352dc0e09dd2d54e50b31d2f56503954d
                  else
                    0x477648102ad30b4e09b8b2b469780c6fceaf7644595b6f150a41d6dba0cb6f1d8b9c8500f1532e285bc549d59688242ca7caa392df138edc767e3b8e8d8c98a99e4c6f192d91643ceb8a63096e773ce5ead1236dce1dcc109286d671d6600025c3c9eacaf87bb6c2b9d185dc2aaa29a6f7752427d01d65ac2f3423a82b8147c20ba9a3ebedbe5d0822f96823166a8c9007c6569ebbd44c5215b874547554e6e560233792224a95e20b4f342196674f429b187c37e9393b4047fad5190fdda2b6b1b19596b65d19974b80aa2c83c4af2c60619b0cb24f6d4008acd2cd58551d8c6c481d4a99e5706ecab59ade84
                else
                  if c < 3 then
                    0x83776226a867c763b3e8bbe1d201996b9a0879c8395933c781114019d6a86003d80b5c64af32dcb997c0534989a84a2f81131b7451d4c6d0330d089554b5141ec92606cde1d7c751108ab1238529d244cc3fb4d41f85c1d587cbb9552f84db019d96b5eeb36184679a5f9118636bef361254280dd3ad071c2a4acb8241b55ada6818d0b37581dea33bf8ecd1920a562db0b870932826415dc84e9002857e37ce42af66e7aaec481001eb5ed5d048959b29461efacb9713390f0a9a3069015b59a8661da928793b4e0ed55cc942a760226dec4c48a72859590e360e113c775657589c62a6652c5a7c974feef7a6
                  else
                    0xac995dbbbd2ac2a5f0754435d397786470c01d20b60acca191b2e9dc2f43993e3d159516ad7c14cfaaadb33f8c336da36355b008bb78932f445c4069438778b3eb1bea533a1d7b06b56735792a0ac15aad4ebe781520bb1669f35c4b9381be7c80071db29306acd6c3b4bc707028c0ce291853017bc21c04e5796ecc2da18c0e992628a8950af943f31cdc0f8efa24088f9f2498df2007e03643b06659be074da820d3a5c66399ad41b83ef5a2f9e4d00a46dd32ead2234ca1e1f7b528dac965ecb90e10b9027b731495ec650ba31a23a6b8853d8f1ea0ebb7263d2dd78506781b1b118a91ca96e5ddfb8b47a
          else
            if b < 4 then
              if c < 1 then
                0x191a01c59d4df285dd1cd0acbdaa587dc342aea5c48a48c19869caf17a73255b13caf2901f275ad80b2aa22c2a2d698014be9bbca9c9cc0e6f8d5010f091198a97c07c7515d79e416574f30869dda6314ba1ab448f4e0c0d3b8f509e53a64c29824d765942ae89cbe22acd0f1ade67ac321e206f01d5501f04a8063306eb6e750d322944f1818aae9c1270c9546118b6e9b0566db56c33134323709dd54b0b58d8965f4d84b0c29a6440ef3aa5805843ae89bb16dc139dc8aaee6908eb52c342b406d504d36477adc7c0b9b80ce687783281717cd20fbb66ae441691e6893917e83473e1305435b4a4a176a9c8
              else
                if c < 2 then
                  0x50b35d93b51e65a91b0cf7e14a4872e8c98459d232aad884ea0baa8260a6b49c47b30c68c4e10fec149444844be1c2e544dba00d15fccc5b29290824aca136459059e250b754bd90015607bab0cf3301574c958def292d9c0c70d5e98d03bcd5d858d96e8b8c5a5b4f4d2223d2dc82a2eb8f987aa11aa8d1acef1f06f817cd872b05e6181ad624d8f3fbbe8624572e92ba1896d395d84cc32748fa1578a15235a6949d292f1ea2efbd05a60d2b06a289eda0121c01e42dae67cf190d4a28cbe86334545ea54373a6d019ad50150a0ff29d8a98c9d9c0f56f1f03849a47b384f72081c31555c3c7af77f22458e3
                else
                  0xa2b3c5cb5743ca0ca3cd6b5632b5f3797d46e0368b074b745095522d648291ce6007adc81b30171ac4f5c7232482ce3bafa3a18d059e98c6d6468cb24b0599e04d943ce7b1231db8342e70b409c7b86661644d153180ceafbe2a693a08c506517b73d4bdbd242e984f9e519a7a084644749eaf570f6a06b9546ec67241c2d5e76e4ad277895ee011516d3cd09ea586452cc5dbb2c0b4d53cfa5f9921dac7966c264cb4c9e8d936240f764f7b220db1a451ce05f94b836a7cd4da17395e18de9bad8468a50a35eb82c561c19f7cd2cf841a5b9633300f408351566dedfc670cd88fdb41ea45557274b876064b3a
            else
              if b < 5 then
                if c < 1 then
                  0xaf5d248f4a2842b2436fa4277cb2903704a29c49c24a667ce49983b1182ed0abcf1fb33ad3f13c883f4ed990a6948b7808c5a737e440c1be3ec9e279273690518c52a4086a07d60cfac49c031adef49387b5890664cec0ba88440a11e271b7bc0f892e6256add531b33b54e99691760c806b0f28f20adf3244c4aef3a1a387a46ad054d0512ee7491f7578b448139e0596bd044222a531872f11801172a5cb269941d56aa3f51487493e0023ba78ae4b039a744585c68a8cd33a6020a76d30e708c936e767509d570e585227dddadd9021d8f5ce82ba62047aedee5c04e012c6122a9f78acaeb5a35a66d310a
                else
                  0x7626f36027830aef117d913abe66266722e91569d0d2eb2f96d3403e6f09ad6e9de7b2e384419629f28802314ae340536f7aef54f65300aa52eb6d574409647800e555de488e43f7d9b9f8decac041f8417f64157c6cb891488d0538d1c997c8db8572a1b9e7ac1b1104331e56411c0d79a6b793d0aeebbc7bb1ad880260c9f71f84cee54924169f76851c9e41c6d685e528c01266ae0571441f7f39371ecace5e607f49cbdb25c79859c136085527b3fa9dd8980e31c46f11daf19eb52a1492089d705fa841b99171b5e1ca0a5ef29624117704cdb566643dc0eb22f6757da168768b4f8e9778f330723602e2
              else
                0x95c06659ac2222509d875d572e8e7c38d03a51f8899d4dcb8c72b0067e12cd67c372baf292a5f1310c4548ce2f50b0524c9639eb200c842796549334ec6b30056738cde6415f67cbc846b33a30af62e21530575aace19ed6b19d4517f669c635cfabc722ed41b637d28b0bd574443a69cde497be35a30ab7523a066fbb395fb300408d4ddb1ba359c7d6ad5df60a7f1c8e52592aa258475335491ee3deab41b64c0419e7917ca717c922c568bbc90f92910e05ea7c66f734e167405b3b452e894527fcaefeeeaeaccf522cc81ed357a8284e41e700a70c9505f07694e6a59f53f4ee97d5e6a163a37e9ced2b94
        else
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0xbdfcb8209f1e3f2b867b8dc0e714d16d9474d085fb34830d68a7d9eb73f9c439aa8bc8bb9bbcc349b52082fbb22b608c1e975b9ae3579fb9f6bb9683749c8a48806463c6ee4f74484f9536950cc0833c1b959aa3e6e889f1227372337518cacf363a745b24aa22562c3173568416d2b5dc2adcb04fcb3cb6b5d1a9d2b2738d8757993243388534c6e753429ccbb55e81d713ef5ab23792ddf27dce50a851153e1ac20dbe65ea49b0e7a2768a69b82d5473197456e1acec1d89ddacc0a57b88328bcaa208fbe6dab4b1575a84def5eb16d794c92a2b52feb115d34c0da32116d53a583928074d8696361c0a3b64
                else
                  0xe1eae5418afbc1e0dc85405fd1f149f0d88a7535e3dc766eb04d2bcd0d750ba8746c49f4393b49adef163a335d30a735bc60ed252bcf72538932ce70d8c8e25152e06b992a3aac5192989fd8d22a2a692f4a9c5f231a0cad338f436c6447797a80c4228e6446b5fba06a40e4328c35b9d357eee4b07a07aa48d1cfb5d30cc36a0e9da817510e69731e405dc9a442d194c5929ddd76ea48d5c785ab07c754f2342afc59bcaeb789ab5e7720e7c7b81027b3c40a72da31c18da60221f39f6cd7d6902cac154b2c16694c42e271bf446620e8ea7ec7c559eeda52e0de3592cd6059dcb9e31f7dc16d974075c5652a
              else
                if c < 3 then
                  0x5914f21ea4dcd81d6f4230b021e8958f4e03bb458578b92288187aa8109b6788369505683dc336b81dcdcf80a700f7b6e13e76016d5d682492dd84005250747f88dc89946786be9f9cdf35b8e2899dfa157851dca4ad0f15dd405690507587ef712d144830dc3804f469b176a0c3f4b4237775ec7c7fb9b6d6bd8690d9e42790553d540310c3e1c1e80d1674efa5a5355462c7f21f0c878e1a4f81a401ba328bc90e7b650fd0a114720a4d0c810c85e2ace2c413d5d50890e678e939b4bedeef057c9207b3b1c27e5e2ef92812eb2579741530bc79bdb98c39abb553475df1c21b1b41b29b17cbcdf3ae9bbbf7
                else
                  if c < 4 then
                    0xa237f5b530406e03e379c062809db6c0b3c6dad2630e91d41b48e94714190241d1dcc8f0e278403ccebb31e4f21c192ed38dba51142456896d913ac69ecb51df13ed303bd18cf3b02898f57e750b4d71a899629839bae84357ae6b4b5426a76a5c0329bec8d17507e6db158c313e35b25b93399ce1df86752970eb14ed0beacea2e26812871133b67e731ed1c786364688765be2c434c124a92e4263b6d8d11f02a55513822ec33732a3a681031a38e1842f40f8353a186e1bc83b4691b2f73b7174e305eb014b3aa4ac468742a11497115c1539b93e8e3b838f07ba5ecb28262a1b9cc8bc9ef1d7c82c8850f2
                  else
                    0xe132f69e4066a66b6f16f2a791f77914b91f58b92e36ee9ef0ab867870e6d67c6a95eacfb02372723567ec8070c154327b011ee035f6e5e6e8acf0322bc6e47d0d164207ad7fc36e71a5e6a483b54da9a71782778a350f6934005eea5562ebb88d49b88d2d91b9845895e665a71b988325473e3d39a31139064ea0e3b8b20c6b9e33c34d30674a9109dc3f205f22b290d6d87a8c135108218ea77c9f71e01c2060127eb8a9462e92255115c1a066becd26588f358439ef68ae2533abdf469eb515c91f64ee45dd1e0ddcb031c938a7c9eb4b1984ddb834a913105788292a47926988754a0c12d7ae49dac07058
            else
              if c < 2 then
                if c < 1 then
                  0x8d424e6b8c36cf923372551e6afd8895aba59a50532840643c820b5a101c44d6c63add1e1d1406b4187a7fb793e19a6f64e2b23667610a8bb7383033a7ad57a0e1a2a8dcc1d136e75d3752545dc04421d70926f691f216b2a7235c98810f152abbad9874238da6f9f2a94c741ab39a4d55768937d0119a54a70951a24519b0e5b13c3d335f1a682e1ab21470013c69145667fb8e570bb6e24e18e10c9543de324c9902dac43d17af9ce15ce0faa6da1540f279c55a89d3728d0d03be09552d3428c067de61755ec46f5efb62d2d1b08b78d282090b43ba7044a38f3f0373e6fa84d84bfccadcdae28045ba1b5b
                else
                  0xae48b5b5b9f44ce7c6800d15627876508e0e2430f8f2992c0bc3143a733cd11a3e28d590514d022fecfdb59de4416c4c727027942c71edbcfe4280cd5dd487e5511030cd4b3702d335e96f111a7a2177370998941dba5d831b5847a50a4273bba0551cc6cf544072f7ba519d183ba156a75e9b3427490c4d13e51b1cc672c278b4a66d8837bb5788eabc243e450e035d3034b97be74926c79e06d1ddd00578ad329d9808104d3a7a7864ded8e7b90b9eaaae4e73e1bb163c7dd1ce30504433a68dc835403103dcf342f1c8aa77d70a1b2172ee7ead76a8ab9bc6c630d23b3972c5100c8cdee8887864758a66a
              else
                if c < 3 then
                  0x96a3ce3dd8a8a33cba1ca339e400315636d0f023129e281ab6f6d26cc493b015b9c1c7c4c586f1c0044f92f3d65ceeec69ec2332a4234853a12d5d46ced8d10911ea1c84e528566f6f32d739f1b6d9bca3062df0bebca31c72a902c18dab05d07a517ace13086db8cbd97e1870ecf16bcd3b68059984613224e26bbe36b29aa1cdde4010ce8495c8da4e709b5ccbb7d519589aae365f115c0ed9f33b8ecdfcc2565b625ca784eef78627eacafe5a880c6ab6e4540b2c73138e0a95bd753cb6b12a208e1c803c8974727292bc4d9adc916ab072b79a9a2c34432303b4fe07aae950cd39451ea976ef6c626e9c91
                else
                  0xc218d59556284502b8716292a8f4043edead006cfc83b6a82afdf0038c5a04282e576db96ab4286f8a1f7c329240fbb9258f13af47903257d954639add3b1d08449fdc0781c8983cbb6cf6210aa765bb337d3545e7b197b5ecd2d8f9d923a9e122b6972741627580198d402f92f6d31598eb1b57d6c9094f48104765a6573314e0d13af1a204078026353ea1bad52be706f7a38328709a350e7c5ac7408b9553cbad37cd4324d8d524de8189b0b6dd863c686afc0e0ca61b20a6ad396a8ae1a6d1aa4859a18d804c81656be135810f79726b12532d69d9c6c9d7e9cf50f9d2864927125d539dda7a2b8101fefb
          else
            if b < 3 then
              if c < 1 then
                0x8a2012a24eb64cab19b24b4aab89374ac887028c53c8aa29561098b31691b6fcedc27355e207eff3087c209371df304ae91a76e61ee4b8f75f09329a55db286c4379aaf6176cf460ed007519a9f20368bc0c97629140d6cb89cb803a0b45d9924a6597b67ab175d1576fc4c34c309a78391cac0d4f09eb640d66da14e0c582598e3978e82ddae60792f71c8692adc2112918a0a8f9e7d96eea2877062dc5b04605b0796e52b8fd07cd9f0f1d0973ccf1a230c7c2ad0a5b690669503cf6ab936792ab22a046231263c54c0531490e9b2737803f0b88240d76ac102910a5f223302032a9b9875827544be3e850f3
              else
                if c < 2 then
                  0x997dec96271ba20c7313bcec08d9aec940f4ef71928f7540dd14047f5c14295e65555cb0c35346c753443db1dd3598c2daa55a99a06350f9a600f3c93562aab182d7ad504ca153887b5b164afcecb0e6051e3245612a241cb3968a375656594f51775596ccd7233b54454ca61a221e1196b1a4bcb30710ca523af6392e71a46ed4e2e267651b33b9a8d516ea4874ef081a58cd87cd0002ca6d3d315ddce68d94421a839442034aabe8741d0c3a42625e836e6b77c28215538c9aadc80aaac79b328b280257e694de0c702d7c2b7049e1fc8bc6722ea611c73697680360f6328677c9561c272cb22d6e886c1946
                else
                  0xc09d45cf791a450893685934dc532ceefd90dfc4fbe7b8125da7199ab89f30854bb8cdd17a5242c22a84b480228bace74ec131d9a9201e85087e99a6bb2e55892c8be90bd3a1f7425439b52ef6f7c0e66d35a75235474888460910e190656a4bd6bb95dc5bda7cbe2a67365ee86d5c60391e8de71815df32c56276bcac538b16cf820d180efcd131f83bac9d91be6d3cd49151a364948f370caf0e0357b588f06ab848178a74c0badaf06761f7925f662171706728b840e9dc59955d6af19b80b472cd7f90fce12607343be8da21a3c1c7a440ee241bbadc70d72c3ba9bb0f7bf25943765f70e72c77799693e6
            else
              if b < 4 then
                if c < 1 then
                  0x26135af0c5b25933e62d677b516e5168dbceb1cbdaea5e496ac9dc9a50d39252a8ccb367b0b4688b65764894c9b2ab53e24346e6102f4926a0a9a3f828b44b58c41eb5c1b7eaf831ba79e2b30252739a95d84c8db7b008316a8130ecddd9b2207334722d46c195601cace2394784281e49f1456a95e6a97abe1668d0a75cbf2868088556571f1bd620b9cc71df16e4ba7aa1a6c2079a3d991b45f80c132bda2e1af173a61d46fdede6359cf3b6a89eda8cef55888233fa9b6d911d355cbc7daaa308a050fc5c15892a126b6ee6be4516fab66ab04e6c6d826c9008c1996750296b99fe05810c2b964c2c04f116
                else
                  0x4ded80a8e3ee95daaf2e578b32331a6a7c0ab17bb52e3221d913fc522d86b5ff1a220c48625d9544917c51e17846100642434f79d083b91ce4c40de256bd14ed010e0217036f3a25edfa17d826a03d05d81faaa40b710854ebf89af533bb10c26dff1473a92a8cdb4d6c4380c2f4cd5e32c36eda888e8ebce73a3805c79edf9583e9490982ec62bd45fa62cc255f66d74c9e351acb0e1b0016c4c37310b075478eec4f10a6963ce3ed9882c0c5d0973c8f39c5e17e55bb34ce80f2a45e230dc3e71487589c4ea6c007738ee005991506643269004e809b482cb393a127048c4aa56393e5129a5d4d039376ca7c
              else
                0x8b3a58a7b47c1a6a6888f22ca6059e00ab42c3b843a56c40708452359c769c11f98ae264de9ea0004e3c6aecda5e5b30310985871ddeb74a18be6c19a9ac49a0b517257727d25a9b52947c171509219bfa97666fee09869de10fe0e10b25f7c90da74cf3085c3a20f1476b0ab6a969a2d2041698e77090727ba4b259b5de08bd1727b01d5c33f130ad4e070c668495c37dbb7c33b9b51c29a83df8059c65979a509e8a160d2b32098f426fea8884e8ba9906a9db421146bb981b9a461f38cdebeb2bdc1601f961203bc84dd63d6c150873853d133731bc39859da84fbbb3d4e2889646129c78306ba4a45508ae
    else
      if a < 22 then
        if a < 21 then
          if b < 2 then
            if b < 1 then
              if c < 2 then
                if c < 1 then
                  0xb42ced2020998c8eaa303ba1241cad69263956747a4dfe9ad34e256253345614575590d8b9bdfa50c804e3cd46a37019c902f32e78b001bab8f2e90526d3e9224bfa260a0511667c0751c88389a4854c9b9ad744863a0398f76922c1fa3e1d624dcc9eaf4a08b44a279fb29d0817606fb931f049ed40c0a76e9c599c06ac1733ca94380849fe9963640ddd14547c940e7ae207696a025eb8ef6cd4af1fad59c6775a7bb5590839ca8a5680906bda09771f0d9ceee5ae55ce73eb989ee82b16da4066da191815b31948c8965958e5f234db1066f814d29b4ba71eca4f4a86278ed6b4f7472daa5d62500ac44873
                else
                  0x5c4782a8976104c6b7c959e16c51ce2b2f02923108d4580341b1f0e9b570a0ccd874a89d89a841ad6ee5a957798c15b2e11b4a5585a43794771e5bfa047ea4da989b418d275002e31a12f83d72182e7603101355506b2fd1ee2416ac113d30060498b7ca2093ef631e04e476b4780db477db64ab9e30522cb5a591814a58f29322286c9cee6d873494392d598658c97a7d50a4c5b0987cd58b8e7669603aac1b214105ba98547073ab30e14483cbe4e0831eabc1f2f0229979266a2b5ddd41f3d130122471e96e598f0f46b848a31e1a56b101b273b86bdfe7beb7569e517d84d9d3b8db15b035156bc67387e6
              else
                if c < 3 then
                  0x40349bf0a3125105e61c772573a86aad44b32134cb1041ef49ebd87e24a236d8127737c2cdc70c84ff04d78009aa9963433de747aeabf2b207b0d9e289a5ebeb575dd27c501d50867a56b402f3f4e6cd4c13866c2ec15a842d8d7fbd3421aedac3aebbdda909700ec1193ba0f0fe3c347f18d4b7584345a7b56370eaf53002fcafc8a2f7954e87750f301d432662480cbd0550d225f9baf8661c5ca9e11e6f45d3f844b1dd3d092699a7c5cd7c37c4fbad7004ab02e9a94e75f418288ce4e93c1c270b851b29c00e16efcab957adefedbe78768832866d8bb5c92680c5e9705473491eafaa2a828c7d2758f947
                else
                  0x8995ab65e790656abae722edbca108d1704fc610e1580a759038af9cd16325f443e2b7702aab1da58098434c05c4b8c2536ae1786c76311e2136c0db5f159318d5d4371721723b8558c6eb2de1550d4b0cb4b1cde39b2e783a1fcba800f10928983a692f538c3968f854c82652ec613e13e749ea92bc6b8918f0dc68a987b25436aba59b6eed89b41889846131355d0b5c0ee7e68a1d5fcd902a1a6f7e41483d22ea912815238a5d390a1cdcc3d928821826c1240096bae5976e21cec0adfbaf10868ec0de4166ac0f82d619a36ec36cc0ec6703d166c548aab705ed7c990b6b3b024a0195b54aea479c33a5f2
            else
              if c < 1 then
                0xf18ecdd23a1040df04278c1036d9af24d9cfbefbe81bac41b5456d069977c5609089485e5d378b0c0b38e1ac646c2843655345bdd5274c8b0ca46860c46d71d382f1bb8086afc7fa2ad25eee6412e10c92afba07bb9bddf385c8da3a5edab2d48a3acf52e514e0f1bbe9bcc9585db2a729b6b34cea98c9e8c5e12eea569af3cdf3273f09a41d8d5f85a01711722a9c52c74707a37983bd0a4cbb13d1134d2cd613538e30b3d6f2399add316e08b9ac5491c8bbd17db3fbccb586a63d986777563866249c7c5eb4dc89e5e425a19d9e7bbdd0a8c004b149cdee972a2d25884060620db387234799914c1d945002
              else
                if c < 2 then
                  0xd6183240f9dbbd7df24f942b666c2319fe56c4032fb43bfb0d0edd45e82a9f6ae878b77a9b8570a2b9341caa301f0cf4b8a7d928c89b80b01f7916a6ee0a9eb9c1d5032b53e1e637e6705ea42078ce0471160059796345509528118be478dbca194a8e37ae6bbe14cc6c8180109ae2b260f060a015869cea6778daed00e19155b428f1d2cc4829e0f41567b21ac565264895561601c208b56deb40396c618a631d685e1c2beaf3bc2f0dee82fed36f34a9d2a1a7ad032c9ed697c48647193502be2513158d9dcc161240452053780abaf191667c90d5cae32f68b9b2380d00edef4b96b9b2dd31843072084c1b
                else
                  0x268e2b6bb7b78a622182457cd51eafeee5c37c296485834578bc25b39bb1a2366c40c583b8d869e11a3b92435069a65a0f7276c042a6b420846332fbdd2c7471a56d26a75f05dcef695de5ca49de28b394a6e4eb37adc368be4147241e92fe8e0b1451ca29a9b810937a6988b21b134e63a558b22664c74a516f35b2d4428930864a8786dbc472cf6ca345dedeb0c47bc1cc59ed9aa18edf26d0fd56dc0b4db6f3598898298aeb3cbdbe99b214718ecb3615589e8cf9bb4500034227f634aa25e5b1dcbe86817a369d0400248438a1d68df6b404c314905929fb5731bd5cee2cd6429421d4c9e248a4b8761821
          else
            if b < 3 then
              if c < 1 then
                0x7c0873e921a7cda99ac16697d7b9f82e81b064cda112f0834a9c8e135efabf3d4612629802f6d783b44170381f5e83ad4e8bea076f1a49da6585c3a45cfc115583a3c302afe38991c129d4e4133691930e03038e22b3c8dee8fa4ac49aceed3169837486fb548845fc1dd8876366b85143b54dfea3140384bfc6c038bcca86b8f1e4c27102554277586f285e67308dd244e1c8c549ac1b7ecbbe1a988a3130e38e9ec388a81c65d276ae89b21330021e74dd85f17391f6c896af226c8a45f79a8200a4b091a4913de006d81ec943736d7089536662767b5161aa307b1688d8acf44c13855ed6cfa72b26eccde7
              else
                0x305d2f32d72a6d7575608b789eb2d901a4b7c5beacbba8e73106044e912735347b8e078f3962693e95afd4c33470012f656943c4388d185ed942b7381e311ac68556c728e83aa1158f5af5ab9a3cede9795d3251050627245e4063af2a1f32b416e907b8c83cca13944306b824d40a8c38064c85438365cbf3901eb2c6394ba5024e6cd7ccfac485f0861eb9dbeddcbbcdb20a30b45d613746dc855b2f9f00ed8c850758ec649cdebc0d12c9ebfc0afa8176278187344abdaafb2545dc3dc6fc22d6060c4771847c159f31b2e45638c0de890a1a1949a36871f3060b43ac660331e51d2e144f1b7e0f2ab07791
            else
              0xceb9ed348396359635e2e1c459131d80c6269066c319cc375dd860e3496e01544c1425765ded2f31bab05aceed80907ca0bee5eadd380653bbd870018c5a1c9a24e2534ad9786f21c985143b10d435fbd32e3d7a0a83c906f5d6eae5cd2197dbf06e65907484b85d88e79d59aad2802774784867169ecc5a8a83d5460a9b1c83eb46e657ddf9707024d0e18396a80e17899ebba6d92d98f732881e2b0078d78671c796409358a5029840ceac9bb31c0131ac5242b242064cda108a0c628d887aa5996e35d20114a710983da6b67de6eeec7c0e514e9a7b56e23eccde81e23dc15ea21933996159463483e16128
        else
          if b < 1 then
            if c < 1 then
              0x7aadc7e5118047bed21135c7d53b8d31d95e3d7e4619b9cf41d9926e3064d5c7ef88a48c0e629e060af8f282c67372c6574038f2f7337a0acf1af1b2626905ec37c6ac5c80ddf41081cb56785e3c53957a3632e9008da6c0b6f654ee9d86ac567532d6b132f55aaab470553710d06732d95ee8949dde9af630b25111fdc8ca140bb9c2b4f2f187b8f2d86c558b1dde3515c9ad5a28dbc6664f32e1b6a629278bb518e7adb7b292afeb9e32449ba7a6fa25bf2eb2c52b5041ddb2c69eed43b01c6f90aec0fa800e93ad87a86d322db6333d3b31f079c35e858cb8d121a7981a72252b11ee612bdb55e536096830
            else
              if c < 2 then
                0x8402dd78edced346240497294e674e79ebfcbdd88d910896e232eae6151b8c1e65465ef0c335ab82c596e645dff2933c08d0cbd2d1c760c1e233121d2a7cf8ce3b41365701bf0c8c5564c85c692631845a61c50fa3c11d4ed37861536b3249ef44f7960936dbd75dba5915250cdc064ede04442c512d3c92e1670dd928a1a49d997b504779ed904629176dfdcb4b20f1ec0d83170b333e4411e60a767d8e4ac074d83b60080fc46f75e3a29cd164063b817bb2f75d39ade339272e1a9da899d815ba496142993029a80f7cce922591ee7b39a7ab715983cd990dbabbc28eb15eac8e43019671a34d7dc0691597
              else
                0x2c3c05e63e712e5bb0ab145d76dd761745e96b19e5a297d523250f740ecb4cb8922729865c7cdd5b4b28afbf08b35a5038c691e2aaf19c865a35f21d357206351df90574e5461ba90db90300f6b193622022d78978e81658af33ec473c80b90d3a99fa829e0b08817744c78c902487ee747837a334bf29d90975bb9218f90c13f037cbf02f12e9e4b3a0ed8e81cc9e5aa861b7ade706571c0c1106409825b37645d038509bbcb197aed78be876e794f61e4af626736ccce4abfb3f70a363c4cf5abc1074899c28d4f2f20c9b990a5ce5786636f38580f6e0b0a442ed5b8621e3e7601b30e3398c5a6146e0f129
          else
            if b < 2 then
              if c < 1 then
                0x81c58c9223e7aca55c7e1e86da4cd927c8e70de34d14de1ce261d13205cde520fadde71f51d2e2a032db4997f884ec329db6148c958d7ba6f85b51414ae3ca4419a1a2278fe8cd54e859756021f9127babe5d874a845e8a45826b7834b8ba88066ac0586941a60ac862b21d53c7157a9d4d32d9d2b472b21eb8ef100b66602b635766bc23d1611e7044d2a087b14134ca0bc3ae563b7bfa5c2462cb53f42e48fc91e291bab2718b30215c979b4f19e86ede47a04761604d58a405c1050d762ec43a36cda2aa692dc90dec3db60b9c96929aa383eec35aeaf5485f863c68d02e46d44258788585e43a090a0bca7
              else
                0xc6a7ca5ac8edc26a50c1b04fb27c1387644b0d0ae426b619604352ea7b59083ab771b21be0d78b06e801ac465a7e0a354c9976e6e732662d117971c75572c1ecc113868da3deff3bc79b5a1b2ec0c8f74d1455cd37311938245744da04232e211583e7c396ca78a77c2e93ccf014cea3a343357d61982ba2d7514f762f1d0409fa4f95730ba7998bb6425efed03e612645369d2eaa1856c327be0aa497be34531d2425d436c5c47c407aa5570ccc5ea30d44de909d426b7cf0cd89bb6a309f1dc516f371c3b6bb1d70c59eda5925e5d997bbd450ed4071644c82dfb94283d6eb6757bbe93546eb8f025c6632b6
            else
              0x1a5bb44e56064d6ef28f1eae99d5f3b9b7dc10f8b608bba3e427723863560ad54425c09882d086852b92a8768faf0eddce99e87f9262c100a7d1c5c5102f31c096f7226179019209ef403704d7a11363ea5048d26ebec14dbbe2d142f23c352dec845e8d84eda20bce099ab70ca66c1f665a07a3e8b923cd10ff30d76e56230a7a4f577bcc15bc014ea7863506c850b0e1d412d4c1039b12273d23a33b08c00446daa9017cee8db8e758217ce6e14d89fc48f84304e4aa3b74c201fd46aef55ded6679f15808251dfb3ec27af20742059ae15a6308a2fce5e9fc18774340da1594910393cc74910195d25c90f2
      else
        if a < 23 then
          if b < 1 then
            if c < 1 then
              0xd01605adcdcf34b0fa735be09ecb4b725b6ed03a2ce1cbea43669be2f297eb86313cf7296eae5472b687e22588982036a4239f218c309337f610f7e42cab5900705d4464465275cd1263e22c175bd8a0adf3bd377de37259a1cb54edc1a305fb65ebb6420e7a93054cb5049c477728f067752253de55f3d41e30436931ad08d60d26e3ce2da7f7008c38916e4a0cd3d4563efba5c7facd1866ccb7962991d320a0413e193c8327706f469848125f0355f1152c0b06bd5d4c4c406d1213329795e845f93b1565b2a27aae61f91024032d61fce2163021d0a8e9b31c86104998a492e5c7e113a3df13905fb39632
            else
              0x5030f897895e514725a6be47369369194e1cd4cad026e0d5dc3a224b7478c91b85576b925b441e87c80d28c4141057c78783ebb76b833c0402c07f24ddc4b426dc20e9fea1b81eae4f0511f3ab0548a3d20960520e13a2f1c80a41c2f621a2b5f37e845218055cde9bb3995121f03b5d3f1d4c75a0872429e0c424021eea60731761a52db4dc4ad4ee048b48a37b33bb71c711747d58cdfef7ad0d01218c7c5c98f1cbba9367170d4651164d41c1a7a68e39ad27159365633d091b10d2629619aad0ae07bde763b7ad30d79c7a2b926f637cf1832976e8194e25a6113beb873c9808d1eb806306087896b1f766
          else
            0x6921b41e095cddb629ee22295900878ddef49c906c7de0a51a98aeea0b4045a1593765473a6644e3c8bbca58445fc533c93623442b5f7351083e4e0c271401e49a97f1d7919d128296f66d334e6e79b9c496b0b015ed631d88d3e07df462883a2e566e45665d0dee4098196b38b0f090abf90d108ed5c1b55a34a306305b72969e9137466657ae8cf4ec34b7a29b22e0d1e0e9dc006311ca81dc1a6a3a5e633f0ddb9ab1d32da7b77e2378e86db93d98b8105a13ab156933492f1d9adbad6b934493f8a9bb1b47c1514556c7225f2b39f71062a276269b2848c9a7ef8214bb01d37f823023ca727fa091852c8f
        else
          0x7c09567e6757ca195f0ed395947320e243c786d424d944975e5e5d5d1ec911c76c345f3877aab8bdcdb65a6001e63ca1106586bf3d61e0b7ebb546bbcc532156551df0fc128d57941b56db0c5b0058f15492166fbfa6243df6f6955e38ed48b8339ab5df90127235106d56bb5b8e66d729ccbdd0129ade004978c36934c8dee0189653451d5cb3169adf46f22fbc97c20060df1a99c4455915ab650d88b74dd42bb97af885cc6213845e47b7b836b21ca13ddb727c68d995d0b854b2139291ee0585c88ba7958484b5427dda78ecb72526f4c0bd4bc6b893e2fe4531f3957eba02cad682ed2160d917415f9df3

def expand (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 11008)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 5504)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 2752)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 1376)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 688)) &&& 0xffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff
  let x := (x ||| (x <<< 344)) &&& 0xffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff
  let x := (x ||| (x <<< 172)) &&& 0xffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000ffffff
  let x := (x ||| (x <<< 86)) &&& 0x3ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff0000000000000000000003ffc000000000000000000000fff
  let x := (x ||| (x <<< 43)) &&& 0x1f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f00000000001f80000000000fc00000000007e00000000003f
  x

def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie 61 49 63 8796093022207 316 pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt 58 :=
  certifiedLie 61 49 63 8796093022207 316 pick data valid

#print axioms TasakaFour.Packed.N058.iso
end TasakaFour.Packed.N058
