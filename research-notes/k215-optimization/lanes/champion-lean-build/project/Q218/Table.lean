module
public import M6.Native

/-!
The exact Q218 table in its sparse native control labels.

Input: q-full218/machine.native.tm, SHA256
c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f.
Direction true means right, matching M6.Zip. Missing rows return none.
The finite engine agreement below reuses only M6.Native.boxLemmas.
It does not establish source simulation, reachability, or nonhalting.
-/

@[expose] public section
namespace Q218.Table
open M6.Zip

/-- The 436 literal transitions of Q218; labels are not densely renumbered. -/
def machine : TMN := fun q read =>
  if q < 137 then
    if q < 58 then
      if q < 28 then
        if q < 14 then
          if q < 6 then
            if q < 3 then
              if q < 1 then
                if q = 0 then
                  if read then some (true, true, 0) else some (true, true, 94)
                else none
              else
                if q < 2 then
                  if q = 1 then
                    if read then some (true, false, 2) else some (false, false, 1)
                  else none
                else
                  if q = 2 then
                    if read then some (true, false, 2) else some (false, false, 3)
                  else none
            else
              if q < 4 then
                if q = 3 then
                  if read then some (true, false, 2) else some (false, false, 5)
                else none
              else
                if q < 5 then
                  if q = 4 then
                    if read then some (false, false, 4) else some (true, true, 6)
                  else none
                else
                  if q = 5 then
                    if read then some (true, false, 2) else some (false, false, 9)
                  else none
          else
            if q < 10 then
              if q < 8 then
                if q = 6 then
                  if read then some (false, true, 10) else some (false, true, 6)
                else none
              else
                if q < 9 then
                  if q = 8 then
                    if read then some (true, true, 13) else some (false, true, 14)
                  else none
                else
                  if q = 9 then
                    if read then some (true, false, 2) else some (false, false, 15)
                  else none
            else
              if q < 12 then
                if q < 11 then
                  if q = 10 then
                    if read then some (false, true, 10) else some (false, false, 16)
                  else none
                else
                  if q = 11 then
                    if read then some (true, true, 18) else some (false, false, 26)
                  else none
              else
                if q < 13 then
                  if q = 12 then
                    if read then some (true, true, 20) else some (false, true, 19)
                  else none
                else
                  if q = 13 then
                    if read then some (true, false, 31) else some (false, false, 91)
                  else none
        else
          if q < 21 then
            if q < 17 then
              if q < 15 then
                if q = 14 then
                  if read then some (false, true, 22) else some (false, false, 11)
                else none
              else
                if q < 16 then
                  if q = 15 then
                    if read then some (true, false, 2) else some (false, false, 23)
                  else none
                else
                  if q = 16 then
                    if read then some (false, false, 1) else some (true, false, 1)
                  else none
            else
              if q < 19 then
                if q < 18 then
                  if q = 17 then
                    if read then some (false, true, 32) else some (false, true, 24)
                  else none
                else
                  if q = 18 then
                    if read then some (false, false, 108) else some (false, true, 96)
                  else none
              else
                if q < 20 then
                  if q = 19 then
                    if read then some (true, true, 29) else some (false, true, 28)
                  else none
                else
                  if q = 20 then
                    if read then some (true, true, 31) else some (false, true, 30)
                  else none
          else
            if q < 24 then
              if q < 22 then
                if q = 21 then
                  if read then some (false, true, 60) else some (false, true, 24)
                else none
              else
                if q < 23 then
                  if q = 22 then
                    if read then some (true, true, 22) else some (false, true, 33)
                  else none
                else
                  if q = 23 then
                    if read then some (true, false, 2) else some (false, false, 34)
                  else none
            else
              if q < 26 then
                if q < 25 then
                  if q = 24 then
                    if read then some (false, true, 0) else some (false, false, 35)
                  else none
                else
                  if q = 25 then
                    if read then some (true, true, 25) else some (false, true, 36)
                  else none
              else
                if q < 27 then
                  if q = 26 then
                    if read then some (true, true, 42) else some (false, true, 194)
                  else none
                else
                  if q = 27 then
                    if read then some (false, false, 40) else some (false, true, 39)
                  else none
      else
        if q < 42 then
          if q < 34 then
            if q < 31 then
              if q < 29 then
                if q = 28 then
                  if read then some (true, true, 42) else some (false, true, 41)
                else none
              else
                if q < 30 then
                  if q = 29 then
                    if read then some (true, true, 44) else some (false, true, 43)
                  else none
                else
                  if q = 30 then
                    if read then some (true, true, 46) else some (false, true, 45)
                  else none
            else
              if q < 32 then
                if q = 31 then
                  if read then some (true, true, 47) else some (false, true, 21)
                else none
              else
                if q < 33 then
                  if q = 32 then
                    if read then some (true, true, 32) else some (false, true, 48)
                  else none
                else
                  if q = 33 then
                    if read then some (true, true, 33) else some (false, true, 32)
                  else none
          else
            if q < 38 then
              if q < 35 then
                if q = 34 then
                  if read then some (true, false, 2) else some (false, false, 75)
                else none
              else
                if q < 36 then
                  if q = 35 then
                    if read then some (true, false, 1) else some (true, true, 35)
                  else none
                else
                  if q = 36 then
                    if read then some (true, true, 36) else some (false, true, 51)
                  else none
            else
              if q < 40 then
                if q < 39 then
                  if q = 38 then
                    if read then some (true, true, 20) else some (false, true, 28)
                  else none
                else
                  if q = 39 then
                    if read then some (false, true, 36) else some (false, false, 11)
                  else none
              else
                if q < 41 then
                  if q = 40 then
                    if read then some (true, false, 54) else some (false, false, 4)
                  else none
                else
                  if q = 41 then
                    if read then some (false, true, 25) else some (false, true, 24)
                  else none
        else
          if q < 49 then
            if q < 45 then
              if q < 43 then
                if q = 42 then
                  if read then some (false, false, 16) else some (false, true, 13)
                else none
              else
                if q < 44 then
                  if q = 43 then
                    if read then some (true, true, 57) else some (false, true, 56)
                  else none
                else
                  if q = 44 then
                    if read then some (true, true, 59) else some (false, true, 58)
                  else none
            else
              if q < 47 then
                if q < 46 then
                  if q = 45 then
                    if read then some (false, true, 55) else some (false, true, 24)
                  else none
                else
                  if q = 46 then
                    if read then some (true, true, 62) else some (false, true, 61)
                  else none
              else
                if q < 48 then
                  if q = 47 then
                    if read then some (false, false, 16) else some (false, true, 63)
                  else none
                else
                  if q = 48 then
                    if read then some (true, true, 48) else some (false, true, 25)
                  else none
          else
            if q < 54 then
              if q < 51 then
                if q = 49 then
                  if read then some (false, true, 64) else some (false, false, 35)
                else none
              else
                if q < 53 then
                  if q = 51 then
                    if read then some (true, true, 51) else some (false, true, 16)
                  else none
                else
                  if q = 53 then
                    if read then some (true, true, 69) else some (false, true, 68)
                  else none
            else
              if q < 56 then
                if q < 55 then
                  if q = 54 then
                    if read then some (true, false, 54) else some (false, false, 40)
                  else none
                else
                  if q = 55 then
                    if read then some (true, true, 55) else some (false, true, 22)
                  else none
              else
                if q < 57 then
                  if q = 56 then
                    if read then some (false, true, 51) else some (false, false, 11)
                  else none
                else
                  if q = 57 then
                    if read then some (false, false, 16) else some (false, true, 61)
                  else none
    else
      if q < 93 then
        if q < 73 then
          if q < 64 then
            if q < 61 then
              if q < 59 then
                if q = 58 then
                  if read then some (true, true, 71) else some (false, true, 70)
                else none
              else
                if q < 60 then
                  if q = 59 then
                    if read then some (true, true, 72) else some (false, true, 62)
                  else none
                else
                  if q = 60 then
                    if read then some (true, true, 60) else some (false, true, 55)
                  else none
            else
              if q < 62 then
                if q = 61 then
                  if read then some (false, true, 25) else some (false, true, 49)
                else none
              else
                if q < 63 then
                  if q = 62 then
                    if read then some (true, false, 73) else some (false, false, 28)
                  else none
                else
                  if q = 63 then
                    if read then some (true, false, 30) else some (false, false, 123)
                  else none
          else
            if q < 69 then
              if q < 66 then
                if q = 64 then
                  if read then some (true, true, 64) else some (false, true, 74)
                else none
              else
                if q < 68 then
                  if q = 66 then
                    if read then some (true, false, 54) else some (true, true, 198)
                  else none
                else
                  if q = 68 then
                    if read then some (true, true, 254) else some (false, true, 77)
                  else none
            else
              if q < 71 then
                if q < 70 then
                  if q = 69 then
                    if read then some (true, true, 31) else some (false, false, 213)
                  else none
                else
                  if q = 70 then
                    if read then some (true, true, 63) else some (false, true, 41)
                  else none
              else
                if q < 72 then
                  if q = 71 then
                    if read then some (true, true, 80) else some (false, false, 91)
                  else none
                else
                  if q = 72 then
                    if read then some (true, false, 81) else some (false, true, 56)
                  else none
        else
          if q < 83 then
            if q < 77 then
              if q < 74 then
                if q = 73 then
                  if read then some (true, true, 83) else some (false, true, 82)
                else none
              else
                if q < 75 then
                  if q = 74 then
                    if read then some (true, true, 64) else some (true, true, 0)
                  else none
                else
                  if q = 75 then
                    if read then some (true, true, 84) else some (false, true, 75)
                  else none
            else
              if q < 81 then
                if q < 80 then
                  if q = 77 then
                    if read then some (true, true, 88) else some (false, true, 87)
                  else none
                else
                  if q = 80 then
                    if read then some (true, false, 138) else some (false, true, 91)
                  else none
              else
                if q < 82 then
                  if q = 81 then
                    if read then some (true, true, 57) else some (false, false, 111)
                  else none
                else
                  if q = 82 then
                    if read then some (false, true, 33) else some (false, true, 49)
                  else none
          else
            if q < 88 then
              if q < 84 then
                if q = 83 then
                  if read then some (false, false, 42) else some (false, true, 93)
                else none
              else
                if q < 87 then
                  if q = 84 then
                    if read then some (true, true, 310) else some (false, true, 53)
                  else none
                else
                  if q = 87 then
                    if read then some (true, true, 21) else some (false, true, 301)
                  else none
            else
              if q < 91 then
                if q < 90 then
                  if q = 88 then
                    if read then some (true, true, 103) else some (false, true, 122)
                  else none
                else
                  if q = 90 then
                    if read then some (true, true, 106) else some (false, true, 105)
                  else none
              else
                if q < 92 then
                  if q = 91 then
                    if read then some (true, true, 81) else some (false, true, 82)
                  else none
                else
                  if q = 92 then
                    if read then some (true, true, 185) else some (false, true, 104)
                  else none
      else
        if q < 108 then
          if q < 100 then
            if q < 96 then
              if q < 94 then
                if q = 93 then
                  if read then some (true, true, 109) else some (false, true, 108)
                else none
              else
                if q < 95 then
                  if q = 94 then
                    if read then some (false, true, 0) else some (false, true, 66)
                  else none
                else
                  if q = 95 then
                    if read then some (true, true, 110) else some (false, true, 27)
                  else none
            else
              if q < 98 then
                if q < 97 then
                  if q = 96 then
                    if read then some (true, true, 100) else some (false, true, 101)
                  else none
                else
                  if q = 97 then
                    if read then some (true, false, 97) else some (true, false, 113)
                  else none
              else
                if q < 99 then
                  if q = 98 then
                    if read then some (true, true, 114) else some (false, true, 19)
                  else none
                else
                  if q = 99 then
                    if read then some (true, true, 61) else some (false, true, 61)
                  else none
          else
            if q < 104 then
              if q < 101 then
                if q = 100 then
                  if read then some (true, true, 164) else some (false, true, 174)
                else none
              else
                if q < 103 then
                  if q = 101 then
                    if read then some (true, true, 500) else some (false, false, 26)
                  else none
                else
                  if q = 103 then
                    if read then some (false, false, 302) else some (false, true, 108)
                  else none
            else
              if q < 106 then
                if q < 105 then
                  if q = 104 then
                    if read then some (true, true, 124) else some (false, true, 123)
                  else none
                else
                  if q = 105 then
                    if read then some (true, true, 59) else some (false, true, 72)
                  else none
              else
                if q < 107 then
                  if q = 106 then
                    if read then some (true, true, 125) else some (false, true, 58)
                  else none
                else
                  if q = 107 then
                    if read then some (true, true, 126) else some (false, true, 21)
                  else none
        else
          if q < 123 then
            if q < 111 then
              if q < 109 then
                if q = 108 then
                  if read then some (false, false, 10) else some (false, true, 21)
                else none
              else
                if q < 110 then
                  if q = 109 then
                    if read then some (true, true, 42) else some (false, true, 62)
                  else none
                else
                  if q = 110 then
                    if read then some (true, true, 8) else some (false, true, 127)
                  else none
            else
              if q < 114 then
                if q < 113 then
                  if q = 111 then
                    if read then some (true, true, 128) else some (false, true, 104)
                  else none
                else
                  if q = 113 then
                    if read then some (false, false, 97) else some (false, false, 302)
                  else none
              else
                if q < 122 then
                  if q = 114 then
                    if read then some (true, true, 107) else some (false, true, 130)
                  else none
                else
                  if q = 122 then
                    if read then some (false, false, 1) else some (false, false, 137)
                  else none
          else
            if q < 126 then
              if q < 124 then
                if q = 123 then
                  if read then some (true, true, 73) else some (false, true, 39)
                else none
              else
                if q < 125 then
                  if q = 124 then
                    if read then some (true, true, 138) else some (false, true, 62)
                  else none
                else
                  if q = 125 then
                    if read then some (true, true, 139) else some (false, true, 62)
                  else none
            else
              if q < 128 then
                if q < 127 then
                  if q = 126 then
                    if read then some (false, false, 16) else some (false, true, 71)
                  else none
                else
                  if q = 127 then
                    if read then some (true, true, 138) else some (false, true, 14)
                  else none
              else
                if q < 130 then
                  if q = 128 then
                    if read then some (true, true, 141) else some (false, true, 21)
                  else none
                else
                  if q = 130 then
                    if read then some (true, false, 20) else some (false, true, 144)
                  else none
  else
    if q < 529 then
      if q < 502 then
        if q < 194 then
          if q < 164 then
            if q < 141 then
              if q < 138 then
                if q = 137 then
                  if read then some (true, true, 70) else some (false, true, 30)
                else none
              else
                if q < 139 then
                  if q = 138 then
                    if read then some (true, false, 130) else some (false, true, 39)
                  else none
                else
                  if q = 139 then
                    if read then some (false, false, 16) else some (false, true, 190)
                  else none
            else
              if q < 144 then
                if q = 141 then
                  if read then some (false, false, 16) else some (false, true, 161)
                else none
              else
                if q < 161 then
                  if q = 144 then
                    if read then some (false, true, 48) else some (false, true, 24)
                  else none
                else
                  if q = 161 then
                    if read then some (false, true, 32) else some (false, true, 49)
                  else none
          else
            if q < 179 then
              if q < 166 then
                if q = 164 then
                  if read then some (true, true, 98) else some (false, true, 77)
                else none
              else
                if q < 174 then
                  if q = 166 then
                    if read then some (true, true, 179) else some (false, true, 19)
                  else none
                else
                  if q = 174 then
                    if read then some (true, true, 28) else some (false, true, 213)
                  else none
            else
              if q < 188 then
                if q < 185 then
                  if q = 179 then
                    if read then some (true, true, 128) else some (false, true, 194)
                  else none
                else
                  if q = 185 then
                    if read then some (true, true, 98) else some (false, true, 107)
                  else none
              else
                if q < 190 then
                  if q = 188 then
                    if read then some (true, true, 111) else some (false, true, 95)
                  else none
                else
                  if q = 190 then
                    if read then some (true, true, 99) else some (false, true, 99)
                  else none
        else
          if q < 221 then
            if q < 198 then
              if q < 196 then
                if q = 194 then
                  if read then some (true, false, 137) else some (false, true, 17)
                else none
              else
                if q < 197 then
                  if q = 196 then
                    if read then some (true, true, 122) else some (false, true, 77)
                  else none
                else
                  if q = 197 then
                    if read then some (true, true, 130) else some (false, true, 109)
                  else none
            else
              if q < 214 then
                if q < 213 then
                  if q = 198 then
                    if read then some (true, false, 113) else some (true, false, 40)
                  else none
                else
                  if q = 213 then
                    if read then some (true, true, 90) else some (false, true, 92)
                  else none
              else
                if q < 217 then
                  if q = 214 then
                    if read then some (true, true, 312) else some (false, true, 188)
                  else none
                else
                  if q = 217 then
                    if read then some (true, true, 196) else some (false, true, 197)
                  else none
          else
            if q < 310 then
              if q < 301 then
                if q = 221 then
                  if read then some (true, true, 217) else some (false, true, 196)
                else none
              else
                if q < 302 then
                  if q = 301 then
                    if read then some (true, true, 103) else some (false, true, 45)
                  else none
                else
                  if q = 302 then
                    if read then some (false, false, 302) else some (false, false, 4)
                  else none
            else
              if q < 500 then
                if q < 312 then
                  if q = 310 then
                    if read then some (true, true, 62) else some (false, true, 214)
                  else none
                else
                  if q = 312 then
                    if read then some (true, true, 38) else some (false, true, 11)
                  else none
              else
                if q < 501 then
                  if q = 500 then
                    if read then some (true, true, 501) else some (false, true, 1303)
                  else none
                else
                  if q = 501 then
                    if read then some (true, true, 1365) else some (false, true, 502)
                  else none
      else
        if q < 515 then
          if q < 508 then
            if q < 505 then
              if q < 503 then
                if q = 502 then
                  if read then some (true, true, 194) else some (false, true, 503)
                else none
              else
                if q < 504 then
                  if q = 503 then
                    if read then some (true, true, 504) else some (false, true, 69)
                  else none
                else
                  if q = 504 then
                    if read then some (true, true, 1343) else some (false, true, 1340)
                  else none
            else
              if q < 506 then
                if q = 505 then
                  if read then some (true, true, 1322) else some (false, true, 12)
                else none
              else
                if q < 507 then
                  if q = 506 then
                    if read then some (true, true, 507) else some (false, true, 1307)
                  else none
                else
                  if q = 507 then
                    if read then some (true, true, 512) else some (false, true, 508)
                  else none
          else
            if q < 511 then
              if q < 509 then
                if q = 508 then
                  if read then some (true, true, 509) else some (false, true, 12)
                else none
              else
                if q < 510 then
                  if q = 509 then
                    if read then some (true, true, 510) else some (false, true, 98)
                  else none
                else
                  if q = 510 then
                    if read then some (true, true, 511) else some (false, true, 90)
                  else none
            else
              if q < 513 then
                if q < 512 then
                  if q = 511 then
                    if read then some (true, true, 99) else some (false, true, 61)
                  else none
                else
                  if q = 512 then
                    if read then some (true, true, 525) else some (false, true, 513)
                  else none
              else
                if q < 514 then
                  if q = 513 then
                    if read then some (true, true, 516) else some (false, true, 514)
                  else none
                else
                  if q = 514 then
                    if read then some (true, true, 515) else some (false, true, 98)
                  else none
        else
          if q < 522 then
            if q < 518 then
              if q < 516 then
                if q = 515 then
                  if read then some (true, true, 1356) else some (false, true, 12)
                else none
              else
                if q < 517 then
                  if q = 516 then
                    if read then some (true, true, 518) else some (false, true, 517)
                  else none
                else
                  if q = 517 then
                    if read then some (true, true, 522) else some (false, true, 518)
                  else none
            else
              if q < 520 then
                if q < 519 then
                  if q = 518 then
                    if read then some (true, true, 519) else some (false, true, 12)
                  else none
                else
                  if q = 519 then
                    if read then some (true, true, 521) else some (false, true, 520)
                  else none
              else
                if q < 521 then
                  if q = 520 then
                    if read then some (true, true, 1300) else some (false, true, 505)
                  else none
                else
                  if q = 521 then
                    if read then some (true, true, 509) else some (false, true, 505)
                  else none
          else
            if q < 525 then
              if q < 523 then
                if q = 522 then
                  if read then some (true, true, 523) else some (false, true, 523)
                else none
              else
                if q < 524 then
                  if q = 523 then
                    if read then some (true, true, 520) else some (false, true, 524)
                  else none
                else
                  if q = 524 then
                    if read then some (true, true, 508) else some (false, true, 90)
                  else none
            else
              if q < 527 then
                if q < 526 then
                  if q = 525 then
                    if read then some (true, true, 527) else some (false, true, 526)
                  else none
                else
                  if q = 526 then
                    if read then some (true, true, 1312) else some (false, true, 1307)
                  else none
              else
                if q < 528 then
                  if q = 527 then
                    if read then some (true, true, 534) else some (false, true, 528)
                  else none
                else
                  if q = 528 then
                    if read then some (true, true, 529) else some (false, true, 1355)
                  else none
    else
      if q < 1320 then
        if q < 1303 then
          if q < 535 then
            if q < 532 then
              if q < 530 then
                if q = 529 then
                  if read then some (true, true, 531) else some (false, true, 530)
                else none
              else
                if q < 531 then
                  if q = 530 then
                    if read then some (true, true, 531) else some (false, true, 505)
                  else none
                else
                  if q = 531 then
                    if read then some (true, true, 532) else some (false, true, 1301)
                  else none
            else
              if q < 533 then
                if q = 532 then
                  if read then some (true, true, 509) else some (false, true, 533)
                else none
              else
                if q < 534 then
                  if q = 533 then
                    if read then some (true, true, 12) else some (false, true, 1312)
                  else none
                else
                  if q = 534 then
                    if read then some (true, true, 536) else some (false, true, 535)
                  else none
          else
            if q < 538 then
              if q < 536 then
                if q = 535 then
                  if read then some (true, true, 1324) else some (false, true, 508)
                else none
              else
                if q < 537 then
                  if q = 536 then
                    if read then some (true, true, 537) else some (false, true, 505)
                  else none
                else
                  if q = 537 then
                    if read then some (true, true, 538) else some (false, true, 1321)
                  else none
            else
              if q < 1301 then
                if q < 1300 then
                  if q = 538 then
                    if read then some (true, true, 526) else some (false, true, 1312)
                  else none
                else
                  if q = 1300 then
                    if read then some (true, true, 61) else some (false, true, 90)
                  else none
              else
                if q < 1302 then
                  if q = 1301 then
                    if read then some (true, true, 61) else some (false, true, 1300)
                  else none
                else
                  if q = 1302 then
                    if read then some (true, true, 1301) else some (false, true, 98)
                  else none
        else
          if q < 1312 then
            if q < 1307 then
              if q < 1305 then
                if q = 1303 then
                  if read then some (true, true, 1302) else some (false, true, 12)
                else none
              else
                if q < 1306 then
                  if q = 1305 then
                    if read then some (true, true, 1307) else some (false, false, 1339)
                  else none
                else
                  if q = 1306 then
                    if read then some (true, true, 1307) else some (false, true, 166)
                  else none
            else
              if q < 1309 then
                if q < 1308 then
                  if q = 1307 then
                    if read then some (true, true, 90) else some (false, false, 1329)
                  else none
                else
                  if q = 1308 then
                    if read then some (true, true, 1303) else some (false, true, 1307)
                  else none
              else
                if q < 1310 then
                  if q = 1309 then
                    if read then some (true, true, 1308) else some (false, true, 1306)
                  else none
                else
                  if q = 1310 then
                    if read then some (true, true, 1309) else some (false, true, 1305)
                  else none
          else
            if q < 1316 then
              if q < 1313 then
                if q = 1312 then
                  if read then some (true, true, 1331) else some (false, true, 19)
                else none
              else
                if q < 1314 then
                  if q = 1313 then
                    if read then some (true, true, 1302) else some (false, true, 1312)
                  else none
                else
                  if q = 1314 then
                    if read then some (true, true, 1312) else some (false, true, 1313)
                  else none
            else
              if q < 1318 then
                if q < 1317 then
                  if q = 1316 then
                    if read then some (true, true, 1305) else some (false, true, 1310)
                  else none
                else
                  if q = 1317 then
                    if read then some (true, true, 1316) else some (false, true, 213)
                  else none
              else
                if q < 1319 then
                  if q = 1318 then
                    if read then some (true, true, 1301) else some (false, true, 166)
                  else none
                else
                  if q = 1319 then
                    if read then some (true, true, 1318) else some (false, true, 12)
                  else none
      else
        if q < 1336 then
          if q < 1329 then
            if q < 1324 then
              if q < 1321 then
                if q = 1320 then
                  if read then some (true, true, 1303) else some (false, true, 1302)
                else none
              else
                if q < 1322 then
                  if q = 1321 then
                    if read then some (true, true, 90) else some (false, true, 1318)
                  else none
                else
                  if q = 1322 then
                    if read then some (true, true, 1300) else some (false, true, 98)
                  else none
            else
              if q < 1327 then
                if q < 1326 then
                  if q = 1324 then
                    if read then some (true, true, 1355) else some (false, true, 1321)
                  else none
                else
                  if q = 1326 then
                    if read then some (true, true, 1345) else some (false, true, 1319)
                  else none
              else
                if q < 1328 then
                  if q = 1327 then
                    if read then some (true, true, 1326) else some (false, true, 1317)
                  else none
                else
                  if q = 1328 then
                    if read then some (true, true, 1327) else some (false, true, 90)
                  else none
          else
            if q < 1332 then
              if q < 1330 then
                if q = 1329 then
                  if read then some (true, true, 1319) else some (false, true, 1328)
                else none
              else
                if q < 1331 then
                  if q = 1330 then
                    if read then some (true, true, 1322) else some (false, true, 166)
                  else none
                else
                  if q = 1331 then
                    if read then some (true, false, 1357) else some (false, true, 61)
                  else none
            else
              if q < 1334 then
                if q < 1333 then
                  if q = 1332 then
                    if read then some (true, true, 61) else some (false, true, 1308)
                  else none
                else
                  if q = 1333 then
                    if read then some (true, true, 1332) else some (false, true, 1331)
                  else none
              else
                if q < 1335 then
                  if q = 1334 then
                    if read then some (true, true, 1333) else some (false, true, 1306)
                  else none
                else
                  if q = 1335 then
                    if read then some (true, true, 1334) else some (false, true, 1333)
                  else none
        else
          if q < 1343 then
            if q < 1339 then
              if q < 1337 then
                if q = 1336 then
                  if read then some (true, true, 1335) else some (false, true, 1329)
                else none
              else
                if q < 1338 then
                  if q = 1337 then
                    if read then some (true, true, 1336) else some (false, true, 98)
                  else none
                else
                  if q = 1338 then
                    if read then some (true, true, 1330) else some (false, true, 1314)
                  else none
            else
              if q < 1341 then
                if q < 1340 then
                  if q = 1339 then
                    if read then some (true, true, 1338) else some (false, true, 1337)
                  else none
                else
                  if q = 1340 then
                    if read then some (true, true, 1339) else some (false, true, 12)
                  else none
              else
                if q < 1342 then
                  if q = 1341 then
                    if read then some (true, true, 1306) else some (false, true, 61)
                  else none
                else
                  if q = 1342 then
                    if read then some (true, true, 506) else some (false, true, 1320)
                  else none
          else
            if q < 1355 then
              if q < 1345 then
                if q = 1343 then
                  if read then some (true, true, 1342) else some (false, true, 1341)
                else none
              else
                if q < 1350 then
                  if q = 1345 then
                    if read then some (true, true, 1324) else some (false, false, 1343)
                  else none
                else
                  if q = 1350 then
                    if read then some (true, true, 1330) else some (false, false, 1309)
                  else none
            else
              if q < 1357 then
                if q < 1356 then
                  if q = 1355 then
                    if read then some (true, false, 1338) else some (false, false, 1329)
                  else none
                else
                  if q = 1356 then
                    if read then some (true, true, 90) else some (false, true, 510)
                  else none
              else
                if q < 1365 then
                  if q = 1357 then
                    if read then some (true, true, 1356) else some (false, true, 1350)
                  else none
                else
                  if q = 1365 then
                    if read then some (false, false, 302) else some (false, true, 221)
                  else none

/-- The 218 listed working labels, with the input start label first. -/
def workingLabels : List Nat := [74, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 75, 77, 80, 81, 82, 83, 84, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 122, 123, 124, 125, 126, 127, 128, 130, 137, 138, 139, 141, 144, 161, 164, 166, 174, 179, 185, 188, 190, 194, 196, 197, 198, 213, 214, 217, 221, 301, 302, 310, 312, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 1300, 1301, 1302, 1303, 1305, 1306, 1307, 1308, 1309, 1310, 1312, 1313, 1314, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1324, 1326, 1327, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343, 1345, 1350, 1355, 1356, 1357, 1365]

/-- Blank-tape starting state in the native table. -/
def start : Nat := 74

/-- Shared engine root state, not the blank-tape starting state. -/
def root : Nat := 84

/-- Terminal target of the native table. -/
def halt : Nat := 254

theorem working_count : workingLabels.length = 218 := by decide +kernel

theorem terminal_row (b : Bool) : machine 254 b = none := by cases b <;> rfl

/-- The exact finite row agreement required by the generic engine theorem. -/
theorem native_agree_rows :
    M6.Native.AgreeRows machine M6.Reference230.tm230 M6.Native.boxRows := by
  decide +kernel

/-- The native increment appends a one-valued spare cell. -/
theorem native_inc_tail : M6.Native.IncTail1 machine := by rfl

/-- All-natural mark, increment, and decrement contracts for this literal table. -/
theorem native_boxes : M6.Runtime.BoxLemmas machine :=
  M6.Native.boxLemmas native_agree_rows native_inc_tail

end Q218.Table
