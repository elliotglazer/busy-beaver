module
public import M6.Zip
public import M6.Source.Cantor

@[expose] public section

namespace EFA303
open M6.Zip

def machine : TMN := fun q read =>
  if q < 151 then
    if q < 75 then
      if q < 37 then
        if q < 18 then
          if q < 9 then
            if q < 4 then
              if q < 2 then
                if q < 1 then
                  if q = 0 then
                    if read then some (true, true, 61) else some (true, true, 1)
                  else none
                else
                  if q = 1 then
                    if read then some (true, true, 1) else some (true, true, 82)
                  else none
              else
                if q < 3 then
                  if q = 2 then
                    if read then some (true, false, 3) else some (false, false, 2)
                  else none
                else
                  if q = 3 then
                    if read then some (true, false, 3) else some (false, false, 4)
                  else none
            else
              if q < 6 then
                if q < 5 then
                  if q = 4 then
                    if read then some (true, false, 3) else some (false, false, 6)
                  else none
                else
                  if q = 5 then
                    if read then some (false, false, 5) else some (true, true, 7)
                  else none
              else
                if q < 7 then
                  if q = 6 then
                    if read then some (true, false, 3) else some (false, false, 9)
                  else none
                else
                  if q < 8 then
                    if q = 7 then
                      if read then some (false, true, 10) else some (false, true, 7)
                    else none
                  else
                    if q = 8 then
                      if read then some (true, true, 13) else some (false, true, 14)
                    else none
          else
            if q < 13 then
              if q < 11 then
                if q < 10 then
                  if q = 9 then
                    if read then some (true, false, 3) else some (false, false, 15)
                  else none
                else
                  if q = 10 then
                    if read then some (false, true, 10) else some (false, false, 16)
                  else none
              else
                if q < 12 then
                  if q = 11 then
                    if read then some (true, true, 18) else some (false, false, 26)
                  else none
                else
                  if q = 12 then
                    if read then some (true, true, 20) else some (false, true, 19)
                  else none
            else
              if q < 15 then
                if q < 14 then
                  if q = 13 then
                    if read then some (true, false, 31) else some (false, false, 79)
                  else none
                else
                  if q = 14 then
                    if read then some (false, true, 22) else some (false, false, 11)
                  else none
              else
                if q < 16 then
                  if q = 15 then
                    if read then some (true, false, 3) else some (false, false, 23)
                  else none
                else
                  if q < 17 then
                    if q = 16 then
                      if read then some (false, false, 2) else some (true, false, 2)
                    else none
                  else
                    if q = 17 then
                      if read then some (false, true, 32) else some (false, true, 24)
                    else none
        else
          if q < 27 then
            if q < 22 then
              if q < 20 then
                if q < 19 then
                  if q = 18 then
                    if read then some (false, false, 95) else some (false, true, 84)
                  else none
                else
                  if q = 19 then
                    if read then some (true, true, 29) else some (false, true, 28)
                  else none
              else
                if q < 21 then
                  if q = 20 then
                    if read then some (true, true, 31) else some (false, true, 30)
                  else none
                else
                  if q = 21 then
                    if read then some (false, true, 57) else some (false, true, 24)
                  else none
            else
              if q < 24 then
                if q < 23 then
                  if q = 22 then
                    if read then some (true, true, 22) else some (false, true, 33)
                  else none
                else
                  if q = 23 then
                    if read then some (true, false, 3) else some (false, false, 34)
                  else none
              else
                if q < 25 then
                  if q = 24 then
                    if read then some (false, true, 1) else some (false, false, 35)
                  else none
                else
                  if q < 26 then
                    if q = 25 then
                      if read then some (true, true, 25) else some (false, true, 36)
                    else none
                  else
                    if q = 26 then
                      if read then some (true, true, 41) else some (false, true, 122)
                    else none
          else
            if q < 32 then
              if q < 29 then
                if q < 28 then
                  if q = 27 then
                    if read then some (false, false, 39) else some (false, true, 38)
                  else none
                else
                  if q = 28 then
                    if read then some (true, true, 41) else some (false, true, 40)
                  else none
              else
                if q < 30 then
                  if q = 29 then
                    if read then some (true, true, 43) else some (false, true, 42)
                  else none
                else
                  if q < 31 then
                    if q = 30 then
                      if read then some (true, true, 45) else some (false, true, 44)
                    else none
                  else
                    if q = 31 then
                      if read then some (true, true, 46) else some (false, true, 21)
                    else none
            else
              if q < 34 then
                if q < 33 then
                  if q = 32 then
                    if read then some (true, true, 32) else some (false, true, 47)
                  else none
                else
                  if q = 33 then
                    if read then some (true, true, 33) else some (false, true, 32)
                  else none
              else
                if q < 35 then
                  if q = 34 then
                    if read then some (true, false, 3) else some (false, false, 69)
                  else none
                else
                  if q < 36 then
                    if q = 35 then
                      if read then some (true, false, 2) else some (true, true, 35)
                    else none
                  else
                    if q = 36 then
                      if read then some (true, true, 36) else some (false, true, 49)
                    else none
      else
        if q < 56 then
          if q < 46 then
            if q < 41 then
              if q < 39 then
                if q < 38 then
                  if q = 37 then
                    if read then some (true, true, 20) else some (false, true, 28)
                  else none
                else
                  if q = 38 then
                    if read then some (false, true, 36) else some (false, false, 11)
                  else none
              else
                if q < 40 then
                  if q = 39 then
                    if read then some (true, false, 51) else some (false, false, 5)
                  else none
                else
                  if q = 40 then
                    if read then some (false, true, 25) else some (false, true, 24)
                  else none
            else
              if q < 43 then
                if q < 42 then
                  if q = 41 then
                    if read then some (false, false, 16) else some (false, true, 13)
                  else none
                else
                  if q = 42 then
                    if read then some (true, true, 54) else some (false, true, 53)
                  else none
              else
                if q < 44 then
                  if q = 43 then
                    if read then some (true, true, 56) else some (false, true, 55)
                  else none
                else
                  if q < 45 then
                    if q = 44 then
                      if read then some (false, true, 52) else some (false, true, 24)
                    else none
                  else
                    if q = 45 then
                      if read then some (true, true, 59) else some (false, true, 58)
                    else none
          else
            if q < 51 then
              if q < 48 then
                if q < 47 then
                  if q = 46 then
                    if read then some (false, false, 16) else some (false, true, 60)
                  else none
                else
                  if q = 47 then
                    if read then some (true, true, 47) else some (false, true, 25)
                  else none
              else
                if q < 49 then
                  if q = 48 then
                    if read then some (false, true, 61) else some (false, false, 35)
                  else none
                else
                  if q < 50 then
                    if q = 49 then
                      if read then some (true, true, 49) else some (false, true, 16)
                    else none
                  else
                    if q = 50 then
                      if read then some (true, true, 64) else some (false, true, 63)
                    else none
            else
              if q < 53 then
                if q < 52 then
                  if q = 51 then
                    if read then some (true, false, 51) else some (false, false, 39)
                  else none
                else
                  if q = 52 then
                    if read then some (true, true, 52) else some (false, true, 22)
                  else none
              else
                if q < 54 then
                  if q = 53 then
                    if read then some (false, true, 49) else some (false, false, 11)
                  else none
                else
                  if q < 55 then
                    if q = 54 then
                      if read then some (false, false, 16) else some (false, true, 58)
                    else none
                  else
                    if q = 55 then
                      if read then some (true, true, 66) else some (false, true, 65)
                    else none
        else
          if q < 65 then
            if q < 60 then
              if q < 58 then
                if q < 57 then
                  if q = 56 then
                    if read then some (true, true, 67) else some (false, true, 59)
                  else none
                else
                  if q = 57 then
                    if read then some (true, true, 57) else some (false, true, 52)
                  else none
              else
                if q < 59 then
                  if q = 58 then
                    if read then some (false, true, 25) else some (false, true, 48)
                  else none
                else
                  if q = 59 then
                    if read then some (true, false, 68) else some (false, false, 28)
                  else none
            else
              if q < 62 then
                if q < 61 then
                  if q = 60 then
                    if read then some (true, false, 30) else some (false, false, 102)
                  else none
                else
                  if q = 61 then
                    if read then some (true, true, 61) else some (false, true, 0)
                  else none
              else
                if q < 63 then
                  if q = 62 then
                    if read then some (true, false, 51) else some (true, true, 125)
                  else none
                else
                  if q < 64 then
                    if q = 63 then
                      if read then some (true, true, 303) else some (false, true, 70)
                    else none
                  else
                    if q = 64 then
                      if read then some (true, true, 31) else some (false, false, 126)
                    else none
          else
            if q < 70 then
              if q < 67 then
                if q < 66 then
                  if q = 65 then
                    if read then some (true, true, 60) else some (false, true, 40)
                  else none
                else
                  if q = 66 then
                    if read then some (true, true, 71) else some (false, false, 79)
                  else none
              else
                if q < 68 then
                  if q = 67 then
                    if read then some (true, false, 72) else some (false, true, 53)
                  else none
                else
                  if q < 69 then
                    if q = 68 then
                      if read then some (true, true, 74) else some (false, true, 73)
                    else none
                  else
                    if q = 69 then
                      if read then some (true, true, 75) else some (false, true, 69)
                    else none
            else
              if q < 72 then
                if q < 71 then
                  if q = 70 then
                    if read then some (true, true, 77) else some (false, true, 76)
                  else none
                else
                  if q = 71 then
                    if read then some (true, false, 110) else some (false, true, 79)
                  else none
              else
                if q < 73 then
                  if q = 72 then
                    if read then some (true, true, 54) else some (false, false, 98)
                  else none
                else
                  if q < 74 then
                    if q = 73 then
                      if read then some (false, true, 33) else some (false, true, 48)
                    else none
                  else
                    if q = 74 then
                      if read then some (false, false, 41) else some (false, true, 81)
                    else none
    else
      if q < 113 then
        if q < 94 then
          if q < 84 then
            if q < 79 then
              if q < 77 then
                if q < 76 then
                  if q = 75 then
                    if read then some (true, true, 132) else some (false, true, 50)
                  else none
                else
                  if q = 76 then
                    if read then some (true, true, 21) else some (false, true, 130)
                  else none
              else
                if q < 78 then
                  if q = 77 then
                    if read then some (true, true, 90) else some (false, true, 101)
                  else none
                else
                  if q = 78 then
                    if read then some (true, true, 93) else some (false, true, 92)
                  else none
            else
              if q < 81 then
                if q < 80 then
                  if q = 79 then
                    if read then some (true, true, 72) else some (false, true, 73)
                  else none
                else
                  if q = 80 then
                    if read then some (true, true, 119) else some (false, true, 91)
                  else none
              else
                if q < 82 then
                  if q = 81 then
                    if read then some (true, true, 96) else some (false, true, 95)
                  else none
                else
                  if q < 83 then
                    if q = 82 then
                      if read then some (false, true, 1) else some (false, true, 62)
                    else none
                  else
                    if q = 83 then
                      if read then some (true, true, 97) else some (false, true, 27)
                    else none
          else
            if q < 89 then
              if q < 86 then
                if q < 85 then
                  if q = 84 then
                    if read then some (true, true, 88) else some (false, true, 89)
                  else none
                else
                  if q = 85 then
                    if read then some (true, false, 85) else some (true, false, 99)
                  else none
              else
                if q < 87 then
                  if q = 86 then
                    if read then some (true, true, 100) else some (false, true, 19)
                  else none
                else
                  if q < 88 then
                    if q = 87 then
                      if read then some (true, true, 58) else some (false, true, 58)
                    else none
                  else
                    if q = 88 then
                      if read then some (true, true, 115) else some (false, true, 117)
                    else none
            else
              if q < 91 then
                if q < 90 then
                  if q = 89 then
                    if read then some (true, true, 134) else some (false, false, 26)
                  else none
                else
                  if q = 90 then
                    if read then some (false, false, 131) else some (false, true, 95)
                  else none
              else
                if q < 92 then
                  if q = 91 then
                    if read then some (true, true, 103) else some (false, true, 102)
                  else none
                else
                  if q < 93 then
                    if q = 92 then
                      if read then some (true, true, 56) else some (false, true, 67)
                    else none
                  else
                    if q = 93 then
                      if read then some (true, true, 104) else some (false, true, 55)
                    else none
        else
          if q < 103 then
            if q < 98 then
              if q < 96 then
                if q < 95 then
                  if q = 94 then
                    if read then some (true, true, 105) else some (false, true, 21)
                  else none
                else
                  if q = 95 then
                    if read then some (false, false, 10) else some (false, true, 21)
                  else none
              else
                if q < 97 then
                  if q = 96 then
                    if read then some (true, true, 41) else some (false, true, 59)
                  else none
                else
                  if q = 97 then
                    if read then some (true, true, 8) else some (false, true, 106)
                  else none
            else
              if q < 100 then
                if q < 99 then
                  if q = 98 then
                    if read then some (true, true, 107) else some (false, true, 91)
                  else none
                else
                  if q = 99 then
                    if read then some (false, false, 85) else some (false, false, 131)
                  else none
              else
                if q < 101 then
                  if q = 100 then
                    if read then some (true, true, 94) else some (false, true, 108)
                  else none
                else
                  if q < 102 then
                    if q = 101 then
                      if read then some (false, false, 2) else some (false, false, 109)
                    else none
                  else
                    if q = 102 then
                      if read then some (true, true, 68) else some (false, true, 38)
                    else none
          else
            if q < 108 then
              if q < 105 then
                if q < 104 then
                  if q = 103 then
                    if read then some (true, true, 110) else some (false, true, 59)
                  else none
                else
                  if q = 104 then
                    if read then some (true, true, 111) else some (false, true, 59)
                  else none
              else
                if q < 106 then
                  if q = 105 then
                    if read then some (false, false, 16) else some (false, true, 66)
                  else none
                else
                  if q < 107 then
                    if q = 106 then
                      if read then some (true, true, 110) else some (false, true, 14)
                    else none
                  else
                    if q = 107 then
                      if read then some (true, true, 112) else some (false, true, 21)
                    else none
            else
              if q < 110 then
                if q < 109 then
                  if q = 108 then
                    if read then some (true, false, 20) else some (false, true, 113)
                  else none
                else
                  if q = 109 then
                    if read then some (true, true, 65) else some (false, true, 30)
                  else none
              else
                if q < 111 then
                  if q = 110 then
                    if read then some (true, false, 108) else some (false, true, 38)
                  else none
                else
                  if q < 112 then
                    if q = 111 then
                      if read then some (false, false, 16) else some (false, true, 121)
                    else none
                  else
                    if q = 112 then
                      if read then some (false, false, 16) else some (false, true, 114)
                    else none
      else
        if q < 132 then
          if q < 122 then
            if q < 117 then
              if q < 115 then
                if q < 114 then
                  if q = 113 then
                    if read then some (false, true, 47) else some (false, true, 24)
                  else none
                else
                  if q = 114 then
                    if read then some (false, true, 32) else some (false, true, 48)
                  else none
              else
                if q < 116 then
                  if q = 115 then
                    if read then some (true, true, 86) else some (false, true, 70)
                  else none
                else
                  if q = 116 then
                    if read then some (true, true, 118) else some (false, true, 19)
                  else none
            else
              if q < 119 then
                if q < 118 then
                  if q = 117 then
                    if read then some (true, true, 28) else some (false, true, 126)
                  else none
                else
                  if q = 118 then
                    if read then some (true, true, 107) else some (false, true, 122)
                  else none
              else
                if q < 120 then
                  if q = 119 then
                    if read then some (true, true, 86) else some (false, true, 94)
                  else none
                else
                  if q < 121 then
                    if q = 120 then
                      if read then some (true, true, 98) else some (false, true, 83)
                    else none
                  else
                    if q = 121 then
                      if read then some (true, true, 87) else some (false, true, 87)
                    else none
          else
            if q < 127 then
              if q < 124 then
                if q < 123 then
                  if q = 122 then
                    if read then some (true, false, 109) else some (false, true, 17)
                  else none
                else
                  if q = 123 then
                    if read then some (true, true, 101) else some (false, true, 70)
                  else none
              else
                if q < 125 then
                  if q = 124 then
                    if read then some (true, true, 108) else some (false, true, 96)
                  else none
                else
                  if q < 126 then
                    if q = 125 then
                      if read then some (true, false, 99) else some (true, false, 39)
                    else none
                  else
                    if q = 126 then
                      if read then some (true, true, 78) else some (false, true, 80)
                    else none
            else
              if q < 129 then
                if q < 128 then
                  if q = 127 then
                    if read then some (true, true, 133) else some (false, true, 120)
                  else none
                else
                  if q = 128 then
                    if read then some (true, true, 123) else some (false, true, 124)
                  else none
              else
                if q < 130 then
                  if q = 129 then
                    if read then some (true, true, 128) else some (false, true, 123)
                  else none
                else
                  if q < 131 then
                    if q = 130 then
                      if read then some (true, true, 90) else some (false, true, 44)
                    else none
                  else
                    if q = 131 then
                      if read then some (false, false, 131) else some (false, false, 5)
                    else none
        else
          if q < 141 then
            if q < 136 then
              if q < 134 then
                if q < 133 then
                  if q = 132 then
                    if read then some (true, true, 59) else some (false, true, 127)
                  else none
                else
                  if q = 133 then
                    if read then some (true, true, 37) else some (false, true, 11)
                  else none
              else
                if q < 135 then
                  if q = 134 then
                    if read then some (true, true, 136) else some (false, true, 135)
                  else none
                else
                  if q = 135 then
                    if read then some (true, true, 87) else some (false, true, 19)
                  else none
            else
              if q < 138 then
                if q < 137 then
                  if q = 136 then
                    if read then some (true, true, 302) else some (false, true, 137)
                  else none
                else
                  if q = 137 then
                    if read then some (true, true, 122) else some (false, true, 138)
                  else none
              else
                if q < 139 then
                  if q = 138 then
                    if read then some (true, true, 142) else some (false, true, 139)
                  else none
                else
                  if q < 140 then
                    if q = 139 then
                      if read then some (true, true, 140) else some (false, true, 91)
                    else none
                  else
                    if q = 140 then
                      if read then some (true, true, 141) else some (false, true, 31)
                    else none
          else
            if q < 146 then
              if q < 143 then
                if q < 142 then
                  if q = 141 then
                    if read then some (true, true, 94) else some (false, true, 91)
                  else none
                else
                  if q = 142 then
                    if read then some (true, true, 152) else some (false, true, 143)
                  else none
              else
                if q < 144 then
                  if q = 143 then
                    if read then some (true, true, 148) else some (false, true, 144)
                  else none
                else
                  if q < 145 then
                    if q = 144 then
                      if read then some (true, true, 146) else some (false, true, 145)
                    else none
                  else
                    if q = 145 then
                      if read then some (true, true, 58) else some (false, true, 19)
                    else none
            else
              if q < 148 then
                if q < 147 then
                  if q = 146 then
                    if read then some (true, true, 147) else some (false, true, 147)
                  else none
                else
                  if q = 147 then
                    if read then some (true, true, 121) else some (false, true, 121)
                  else none
              else
                if q < 149 then
                  if q = 148 then
                    if read then some (true, true, 121) else some (false, true, 149)
                  else none
                else
                  if q < 150 then
                    if q = 149 then
                      if read then some (true, true, 150) else some (false, true, 145)
                    else none
                  else
                    if q = 150 then
                      if read then some (true, true, 151) else some (false, true, 147)
                    else none
  else
    if q < 227 then
      if q < 189 then
        if q < 170 then
          if q < 160 then
            if q < 155 then
              if q < 153 then
                if q < 152 then
                  if q = 151 then
                    if read then some (true, true, 147) else some (false, true, 121)
                  else none
                else
                  if q = 152 then
                    if read then some (true, true, 215) else some (false, true, 153)
                  else none
              else
                if q < 154 then
                  if q = 153 then
                    if read then some (true, true, 157) else some (false, true, 154)
                  else none
                else
                  if q = 154 then
                    if read then some (true, true, 269) else some (false, true, 155)
                  else none
            else
              if q < 157 then
                if q < 156 then
                  if q = 155 then
                    if read then some (true, true, 268) else some (false, true, 19)
                  else none
                else
                  if q = 156 then
                    if read then some (true, true, 87) else some (false, true, 58)
                  else none
              else
                if q < 158 then
                  if q = 157 then
                    if read then some (true, true, 205) else some (false, true, 158)
                  else none
                else
                  if q < 159 then
                    if q = 158 then
                      if read then some (true, true, 159) else some (false, true, 268)
                    else none
                  else
                    if q = 159 then
                      if read then some (true, true, 163) else some (false, true, 160)
                    else none
          else
            if q < 165 then
              if q < 162 then
                if q < 161 then
                  if q = 160 then
                    if read then some (true, true, 161) else some (false, true, 294)
                  else none
                else
                  if q = 161 then
                    if read then some (true, true, 280) else some (false, true, 162)
                  else none
              else
                if q < 163 then
                  if q = 162 then
                    if read then some (true, true, 78) else some (false, true, 116)
                  else none
                else
                  if q < 164 then
                    if q = 163 then
                      if read then some (true, true, 191) else some (false, true, 164)
                    else none
                  else
                    if q = 164 then
                      if read then some (true, true, 170) else some (false, true, 165)
                    else none
            else
              if q < 167 then
                if q < 166 then
                  if q = 165 then
                    if read then some (true, true, 166) else some (false, true, 116)
                  else none
                else
                  if q = 166 then
                    if read then some (true, true, 169) else some (false, true, 167)
                  else none
              else
                if q < 168 then
                  if q = 167 then
                    if read then some (true, true, 168) else some (false, true, 296)
                  else none
                else
                  if q < 169 then
                    if q = 168 then
                      if read then some (true, true, 86) else some (false, true, 268)
                    else none
                  else
                    if q = 169 then
                      if read then some (true, true, 270) else some (false, true, 148)
                    else none
        else
          if q < 179 then
            if q < 174 then
              if q < 172 then
                if q < 171 then
                  if q = 170 then
                    if read then some (true, true, 184) else some (false, true, 171)
                  else none
                else
                  if q = 171 then
                    if read then some (true, true, 181) else some (false, true, 172)
                  else none
              else
                if q < 173 then
                  if q = 172 then
                    if read then some (true, true, 178) else some (false, true, 173)
                  else none
                else
                  if q = 173 then
                    if read then some (true, true, 301) else some (false, true, 19)
                  else none
            else
              if q < 176 then
                if q < 175 then
                  if q = 174 then
                    if read then some (true, true, 282) else some (false, true, 175)
                  else none
                else
                  if q = 175 then
                    if read then some (true, true, 176) else some (false, true, 155)
                  else none
              else
                if q < 177 then
                  if q = 176 then
                    if read then some (true, true, 121) else some (false, true, 145)
                  else none
                else
                  if q < 178 then
                    if q = 177 then
                      if read then some (true, true, 78) else some (false, true, 268)
                    else none
                  else
                    if q = 178 then
                      if read then some (true, true, 271) else some (false, true, 283)
                    else none
          else
            if q < 184 then
              if q < 181 then
                if q < 180 then
                  if q = 179 then
                    if read then some (true, true, 282) else some (false, true, 180)
                  else none
                else
                  if q = 180 then
                    if read then some (true, true, 147) else some (false, true, 145)
                  else none
              else
                if q < 182 then
                  if q = 181 then
                    if read then some (true, true, 182) else some (false, true, 284)
                  else none
                else
                  if q < 183 then
                    if q = 182 then
                      if read then some (true, true, 177) else some (false, true, 183)
                    else none
                  else
                    if q = 183 then
                      if read then some (true, true, 148) else some (false, true, 19)
                    else none
            else
              if q < 186 then
                if q < 185 then
                  if q = 184 then
                    if read then some (true, true, 185) else some (false, true, 285)
                  else none
                else
                  if q = 185 then
                    if read then some (true, true, 187) else some (false, true, 186)
                  else none
              else
                if q < 187 then
                  if q = 186 then
                    if read then some (true, true, 176) else some (false, true, 145)
                  else none
                else
                  if q < 188 then
                    if q = 187 then
                      if read then some (true, true, 189) else some (false, true, 188)
                    else none
                  else
                    if q = 188 then
                      if read then some (true, true, 177) else some (false, true, 298)
                    else none
      else
        if q < 208 then
          if q < 198 then
            if q < 193 then
              if q < 191 then
                if q < 190 then
                  if q = 189 then
                    if read then some (true, true, 284) else some (false, true, 190)
                  else none
                else
                  if q = 190 then
                    if read then some (true, true, 151) else some (false, true, 145)
                  else none
              else
                if q < 192 then
                  if q = 191 then
                    if read then some (true, true, 192) else some (false, true, 271)
                  else none
                else
                  if q = 192 then
                    if read then some (true, true, 200) else some (false, true, 193)
                  else none
            else
              if q < 195 then
                if q < 194 then
                  if q = 193 then
                    if read then some (true, true, 197) else some (false, true, 272)
                  else none
                else
                  if q = 194 then
                    if read then some (true, true, 155) else some (false, true, 195)
                  else none
              else
                if q < 196 then
                  if q = 195 then
                    if read then some (true, true, 196) else some (false, true, 268)
                  else none
                else
                  if q < 197 then
                    if q = 196 then
                      if read then some (true, true, 148) else some (false, true, 190)
                    else none
                  else
                    if q = 197 then
                      if read then some (true, true, 198) else some (false, true, 269)
                    else none
          else
            if q < 203 then
              if q < 200 then
                if q < 199 then
                  if q = 198 then
                    if read then some (true, true, 199) else some (false, true, 268)
                  else none
                else
                  if q = 199 then
                    if read then some (true, true, 176) else some (false, true, 190)
                  else none
              else
                if q < 201 then
                  if q = 200 then
                    if read then some (true, true, 202) else some (false, true, 201)
                  else none
                else
                  if q < 202 then
                    if q = 201 then
                      if read then some (true, true, 180) else some (false, true, 145)
                    else none
                  else
                    if q = 202 then
                      if read then some (true, true, 204) else some (false, true, 203)
                    else none
            else
              if q < 205 then
                if q < 204 then
                  if q = 203 then
                    if read then some (true, true, 274) else some (false, true, 273)
                  else none
                else
                  if q = 204 then
                    if read then some (true, true, 273) else some (false, true, 190)
                  else none
              else
                if q < 206 then
                  if q = 205 then
                    if read then some (true, true, 207) else some (false, true, 206)
                  else none
                else
                  if q < 207 then
                    if q = 206 then
                      if read then some (true, true, 182) else some (false, true, 144)
                    else none
                  else
                    if q = 207 then
                      if read then some (true, true, 209) else some (false, true, 208)
                    else none
        else
          if q < 217 then
            if q < 212 then
              if q < 210 then
                if q < 209 then
                  if q = 208 then
                    if read then some (true, true, 144) else some (false, true, 155)
                  else none
                else
                  if q = 209 then
                    if read then some (true, true, 212) else some (false, true, 210)
                  else none
              else
                if q < 211 then
                  if q = 210 then
                    if read then some (true, true, 211) else some (false, true, 186)
                  else none
                else
                  if q = 211 then
                    if read then some (true, true, 180) else some (false, true, 274)
                  else none
            else
              if q < 214 then
                if q < 213 then
                  if q = 212 then
                    if read then some (true, true, 214) else some (false, true, 213)
                  else none
                else
                  if q = 213 then
                    if read then some (true, true, 144) else some (false, true, 275)
                  else none
              else
                if q < 215 then
                  if q = 214 then
                    if read then some (true, true, 149) else some (false, true, 268)
                  else none
                else
                  if q < 216 then
                    if q = 215 then
                      if read then some (true, true, 249) else some (false, true, 216)
                    else none
                  else
                    if q = 216 then
                      if read then some (true, true, 238) else some (false, true, 217)
                    else none
          else
            if q < 222 then
              if q < 219 then
                if q < 218 then
                  if q = 217 then
                    if read then some (true, true, 228) else some (false, true, 218)
                  else none
                else
                  if q = 218 then
                    if read then some (true, true, 219) else some (false, true, 19)
                  else none
              else
                if q < 220 then
                  if q = 219 then
                    if read then some (true, true, 220) else some (false, true, 274)
                  else none
                else
                  if q < 221 then
                    if q = 220 then
                      if read then some (true, true, 225) else some (false, true, 221)
                    else none
                  else
                    if q = 221 then
                      if read then some (true, true, 223) else some (false, true, 222)
                    else none
            else
              if q < 224 then
                if q < 223 then
                  if q = 222 then
                    if read then some (true, true, 273) else some (false, true, 19)
                  else none
                else
                  if q = 223 then
                    if read then some (true, true, 224) else some (false, true, 149)
                  else none
              else
                if q < 225 then
                  if q = 224 then
                    if read then some (true, true, 78) else some (false, true, 145)
                  else none
                else
                  if q < 226 then
                    if q = 225 then
                      if read then some (true, true, 227) else some (false, true, 226)
                    else none
                  else
                    if q = 226 then
                      if read then some (true, true, 149) else some (false, true, 190)
                    else none
    else
      if q < 265 then
        if q < 246 then
          if q < 236 then
            if q < 231 then
              if q < 229 then
                if q < 228 then
                  if q = 227 then
                    if read then some (true, true, 177) else some (false, true, 149)
                  else none
                else
                  if q = 228 then
                    if read then some (true, true, 230) else some (false, true, 229)
                  else none
              else
                if q < 230 then
                  if q = 229 then
                    if read then some (true, true, 116) else some (false, true, 268)
                  else none
                else
                  if q = 230 then
                    if read then some (true, true, 233) else some (false, true, 286)
                  else none
            else
              if q < 233 then
                if q < 232 then
                  if q = 231 then
                    if read then some (true, true, 282) else some (false, true, 232)
                  else none
                else
                  if q = 232 then
                    if read then some (true, true, 271) else some (false, true, 116)
                  else none
              else
                if q < 234 then
                  if q = 233 then
                    if read then some (true, true, 234) else some (false, true, 276)
                  else none
                else
                  if q < 235 then
                    if q = 234 then
                      if read then some (true, true, 236) else some (false, true, 235)
                    else none
                  else
                    if q = 235 then
                      if read then some (true, true, 12) else some (false, true, 162)
                    else none
          else
            if q < 241 then
              if q < 238 then
                if q < 237 then
                  if q = 236 then
                    if read then some (true, true, 288) else some (false, true, 237)
                  else none
                else
                  if q = 237 then
                    if read then some (true, true, 177) else some (false, true, 162)
                  else none
              else
                if q < 239 then
                  if q = 238 then
                    if read then some (true, true, 242) else some (false, true, 289)
                  else none
                else
                  if q < 240 then
                    if q = 239 then
                      if read then some (true, true, 240) else some (false, true, 295)
                    else none
                  else
                    if q = 240 then
                      if read then some (true, true, 241) else some (false, true, 177)
                    else none
            else
              if q < 243 then
                if q < 242 then
                  if q = 241 then
                    if read then some (true, true, 300) else some (false, true, 176)
                  else none
                else
                  if q = 242 then
                    if read then some (true, true, 247) else some (false, true, 243)
                  else none
              else
                if q < 244 then
                  if q = 243 then
                    if read then some (true, true, 244) else some (false, true, 176)
                  else none
                else
                  if q < 245 then
                    if q = 244 then
                      if read then some (true, true, 299) else some (false, true, 245)
                    else none
                  else
                    if q = 245 then
                      if read then some (true, true, 246) else some (false, true, 297)
                    else none
        else
          if q < 255 then
            if q < 250 then
              if q < 248 then
                if q < 247 then
                  if q = 246 then
                    if read then some (true, true, 86) else some (false, true, 180)
                  else none
                else
                  if q = 247 then
                    if read then some (true, true, 248) else some (false, true, 282)
                  else none
              else
                if q < 249 then
                  if q = 248 then
                    if read then some (true, true, 182) else some (false, true, 277)
                  else none
                else
                  if q = 249 then
                    if read then some (true, true, 279) else some (false, true, 250)
                  else none
            else
              if q < 252 then
                if q < 251 then
                  if q = 250 then
                    if read then some (true, true, 254) else some (false, true, 278)
                  else none
                else
                  if q = 251 then
                    if read then some (true, true, 252) else some (false, true, 182)
                  else none
              else
                if q < 253 then
                  if q = 252 then
                    if read then some (true, true, 253) else some (false, true, 168)
                  else none
                else
                  if q < 254 then
                    if q = 253 then
                      if read then some (true, true, 188) else some (false, true, 186)
                    else none
                  else
                    if q = 254 then
                      if read then some (true, true, 259) else some (false, true, 255)
                    else none
          else
            if q < 260 then
              if q < 257 then
                if q < 256 then
                  if q = 255 then
                    if read then some (true, true, 290) else some (false, true, 256)
                  else none
                else
                  if q = 256 then
                    if read then some (true, true, 176) else some (false, true, 116)
                  else none
              else
                if q < 258 then
                  if q = 257 then
                    if read then some (true, true, 177) else some (false, true, 258)
                  else none
                else
                  if q < 259 then
                    if q = 258 then
                      if read then some (true, true, 268) else some (false, true, 180)
                    else none
                  else
                    if q = 259 then
                      if read then some (true, true, 257) else some (false, true, 260)
                    else none
            else
              if q < 262 then
                if q < 261 then
                  if q = 260 then
                    if read then some (true, true, 12) else some (false, true, 256)
                  else none
                else
                  if q = 261 then
                    if read then some (true, true, 262) else some (false, true, 253)
                  else none
              else
                if q < 263 then
                  if q = 262 then
                    if read then some (true, true, 264) else some (false, true, 263)
                  else none
                else
                  if q < 264 then
                    if q = 263 then
                      if read then some (true, true, 282) else some (false, true, 268)
                    else none
                  else
                    if q = 264 then
                      if read then some (true, true, 267) else some (false, true, 265)
                    else none
      else
        if q < 284 then
          if q < 274 then
            if q < 269 then
              if q < 267 then
                if q < 266 then
                  if q = 265 then
                    if read then some (true, true, 266) else some (false, true, 296)
                  else none
                else
                  if q = 266 then
                    if read then some (true, true, 145) else some (false, true, 19)
                  else none
              else
                if q < 268 then
                  if q = 267 then
                    if read then some (true, true, 224) else some (false, true, 222)
                  else none
                else
                  if q = 268 then
                    if read then some (true, true, 156) else some (false, true, 78)
                  else none
            else
              if q < 271 then
                if q < 270 then
                  if q = 269 then
                    if read then some (true, true, 148) else some (false, true, 78)
                  else none
                else
                  if q = 270 then
                    if read then some (true, true, 281) else some (false, true, 78)
                  else none
              else
                if q < 272 then
                  if q = 271 then
                    if read then some (true, true, 268) else some (false, true, 12)
                  else none
                else
                  if q < 273 then
                    if q = 272 then
                      if read then some (true, true, 194) else some (false, true, 78)
                    else none
                  else
                    if q = 273 then
                      if read then some (true, true, 268) else some (false, true, 78)
                    else none
          else
            if q < 279 then
              if q < 276 then
                if q < 275 then
                  if q = 274 then
                    if read then some (true, true, 145) else some (false, true, 78)
                  else none
                else
                  if q = 275 then
                    if read then some (true, true, 177) else some (false, true, 78)
                  else none
              else
                if q < 277 then
                  if q = 276 then
                    if read then some (true, true, 287) else some (false, true, 78)
                  else none
                else
                  if q < 278 then
                    if q = 277 then
                      if read then some (true, true, 86) else some (false, true, 78)
                    else none
                  else
                    if q = 278 then
                      if read then some (true, true, 251) else some (false, true, 12)
                    else none
            else
              if q < 281 then
                if q < 280 then
                  if q = 279 then
                    if read then some (true, true, 261) else some (false, true, 12)
                  else none
                else
                  if q = 280 then
                    if read then some (true, true, 12) else some (false, true, 86)
                  else none
              else
                if q < 282 then
                  if q = 281 then
                    if read then some (true, true, 268) else some (false, true, 86)
                  else none
                else
                  if q < 283 then
                    if q = 282 then
                      if read then some (true, true, 177) else some (false, true, 280)
                    else none
                  else
                    if q = 283 then
                      if read then some (true, true, 179) else some (false, true, 281)
                    else none
        else
          if q < 293 then
            if q < 288 then
              if q < 286 then
                if q < 285 then
                  if q = 284 then
                    if read then some (true, true, 293) else some (false, true, 280)
                  else none
                else
                  if q = 285 then
                    if read then some (true, true, 284) else some (false, true, 281)
                  else none
              else
                if q < 287 then
                  if q = 286 then
                    if read then some (true, true, 231) else some (false, true, 281)
                  else none
                else
                  if q = 287 then
                    if read then some (true, true, 168) else some (false, true, 280)
                  else none
            else
              if q < 290 then
                if q < 289 then
                  if q = 288 then
                    if read then some (true, true, 229) else some (false, true, 280)
                  else none
                else
                  if q = 289 then
                    if read then some (true, true, 239) else some (false, true, 300)
                  else none
              else
                if q < 291 then
                  if q = 290 then
                    if read then some (true, true, 268) else some (false, true, 291)
                  else none
                else
                  if q < 292 then
                    if q = 291 then
                      if read then some (true, true, 257) else some (false, true, 86)
                    else none
                  else
                    if q = 292 then
                      if read then some (true, true, 58) else some (false, true, 78)
                    else none
          else
            if q < 298 then
              if q < 295 then
                if q < 294 then
                  if q = 293 then
                    if read then some (true, true, 58) else some (false, true, 292)
                  else none
                else
                  if q = 294 then
                    if read then some (true, true, 296) else some (false, false, 301)
                  else none
              else
                if q < 296 then
                  if q = 295 then
                    if read then some (true, true, 296) else some (false, true, 116)
                  else none
                else
                  if q < 297 then
                    if q = 296 then
                      if read then some (true, true, 78) else some (false, false, 299)
                    else none
                  else
                    if q = 297 then
                      if read then some (true, true, 273) else some (false, true, 12)
                    else none
            else
              if q < 300 then
                if q < 299 then
                  if q = 298 then
                    if read then some (true, true, 180) else some (false, true, 78)
                  else none
                else
                  if q = 299 then
                    if read then some (true, true, 297) else some (false, true, 298)
                  else none
              else
                if q < 301 then
                  if q = 300 then
                    if read then some (true, true, 78) else some (false, true, 86)
                  else none
                else
                  if q < 302 then
                    if q = 301 then
                      if read then some (true, true, 174) else some (false, true, 300)
                    else none
                  else
                    if q = 302 then
                      if read then some (false, false, 131) else some (false, true, 129)
                    else none

def blank : Conf := ⟨0, [], []⟩

def workingLabels : List Nat := List.range 303

namespace Native

def machine : TMN := fun q read =>
  if q < 517 then
    if q < 84 then
      if q < 39 then
        if q < 19 then
          if q < 10 then
            if q < 4 then
              if q < 2 then
                if q < 1 then
                  if q = 0 then
                    if read then some (true, true, 0) else some (true, true, 94)
                  else none
                else
                  if q = 1 then
                    if read then some (true, false, 2) else some (false, false, 1)
                  else none
              else
                if q < 3 then
                  if q = 2 then
                    if read then some (true, false, 2) else some (false, false, 3)
                  else none
                else
                  if q = 3 then
                    if read then some (true, false, 2) else some (false, false, 5)
                  else none
            else
              if q < 6 then
                if q < 5 then
                  if q = 4 then
                    if read then some (false, false, 4) else some (true, true, 6)
                  else none
                else
                  if q = 5 then
                    if read then some (true, false, 2) else some (false, false, 9)
                  else none
              else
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
            if q < 14 then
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
              if q < 16 then
                if q < 15 then
                  if q = 14 then
                    if read then some (false, true, 22) else some (false, false, 11)
                  else none
                else
                  if q = 15 then
                    if read then some (true, false, 2) else some (false, false, 23)
                  else none
              else
                if q < 17 then
                  if q = 16 then
                    if read then some (false, false, 1) else some (true, false, 1)
                  else none
                else
                  if q < 18 then
                    if q = 17 then
                      if read then some (false, true, 32) else some (false, true, 24)
                    else none
                  else
                    if q = 18 then
                      if read then some (false, false, 108) else some (false, true, 96)
                    else none
        else
          if q < 28 then
            if q < 23 then
              if q < 21 then
                if q < 20 then
                  if q = 19 then
                    if read then some (true, true, 29) else some (false, true, 28)
                  else none
                else
                  if q = 20 then
                    if read then some (true, true, 31) else some (false, true, 30)
                  else none
              else
                if q < 22 then
                  if q = 21 then
                    if read then some (false, true, 60) else some (false, true, 24)
                  else none
                else
                  if q = 22 then
                    if read then some (true, true, 22) else some (false, true, 33)
                  else none
            else
              if q < 25 then
                if q < 24 then
                  if q = 23 then
                    if read then some (true, false, 2) else some (false, false, 34)
                  else none
                else
                  if q = 24 then
                    if read then some (false, true, 0) else some (false, false, 35)
                  else none
              else
                if q < 26 then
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
            if q < 33 then
              if q < 30 then
                if q < 29 then
                  if q = 28 then
                    if read then some (true, true, 42) else some (false, true, 41)
                  else none
                else
                  if q = 29 then
                    if read then some (true, true, 44) else some (false, true, 43)
                  else none
              else
                if q < 31 then
                  if q = 30 then
                    if read then some (true, true, 46) else some (false, true, 45)
                  else none
                else
                  if q < 32 then
                    if q = 31 then
                      if read then some (true, true, 47) else some (false, true, 21)
                    else none
                  else
                    if q = 32 then
                      if read then some (true, true, 32) else some (false, true, 48)
                    else none
            else
              if q < 35 then
                if q < 34 then
                  if q = 33 then
                    if read then some (true, true, 33) else some (false, true, 32)
                  else none
                else
                  if q = 34 then
                    if read then some (true, false, 2) else some (false, false, 75)
                  else none
              else
                if q < 36 then
                  if q = 35 then
                    if read then some (true, false, 1) else some (true, true, 35)
                  else none
                else
                  if q < 38 then
                    if q = 36 then
                      if read then some (true, true, 36) else some (false, true, 51)
                    else none
                  else
                    if q = 38 then
                      if read then some (true, true, 20) else some (false, true, 28)
                    else none
      else
        if q < 60 then
          if q < 48 then
            if q < 43 then
              if q < 41 then
                if q < 40 then
                  if q = 39 then
                    if read then some (false, true, 36) else some (false, false, 11)
                  else none
                else
                  if q = 40 then
                    if read then some (true, false, 54) else some (false, false, 4)
                  else none
              else
                if q < 42 then
                  if q = 41 then
                    if read then some (false, true, 25) else some (false, true, 24)
                  else none
                else
                  if q = 42 then
                    if read then some (false, false, 16) else some (false, true, 13)
                  else none
            else
              if q < 45 then
                if q < 44 then
                  if q = 43 then
                    if read then some (true, true, 57) else some (false, true, 56)
                  else none
                else
                  if q = 44 then
                    if read then some (true, true, 59) else some (false, true, 58)
                  else none
              else
                if q < 46 then
                  if q = 45 then
                    if read then some (false, true, 55) else some (false, true, 24)
                  else none
                else
                  if q < 47 then
                    if q = 46 then
                      if read then some (true, true, 62) else some (false, true, 61)
                    else none
                  else
                    if q = 47 then
                      if read then some (false, false, 16) else some (false, true, 63)
                    else none
          else
            if q < 55 then
              if q < 51 then
                if q < 49 then
                  if q = 48 then
                    if read then some (true, true, 48) else some (false, true, 25)
                  else none
                else
                  if q = 49 then
                    if read then some (false, true, 64) else some (false, false, 35)
                  else none
              else
                if q < 53 then
                  if q = 51 then
                    if read then some (true, true, 51) else some (false, true, 16)
                  else none
                else
                  if q < 54 then
                    if q = 53 then
                      if read then some (true, true, 69) else some (false, true, 68)
                    else none
                  else
                    if q = 54 then
                      if read then some (true, false, 54) else some (false, false, 40)
                    else none
            else
              if q < 57 then
                if q < 56 then
                  if q = 55 then
                    if read then some (true, true, 55) else some (false, true, 22)
                  else none
                else
                  if q = 56 then
                    if read then some (false, true, 51) else some (false, false, 11)
                  else none
              else
                if q < 58 then
                  if q = 57 then
                    if read then some (false, false, 16) else some (false, true, 61)
                  else none
                else
                  if q < 59 then
                    if q = 58 then
                      if read then some (true, true, 71) else some (false, true, 70)
                    else none
                  else
                    if q = 59 then
                      if read then some (true, true, 72) else some (false, true, 62)
                    else none
        else
          if q < 71 then
            if q < 64 then
              if q < 62 then
                if q < 61 then
                  if q = 60 then
                    if read then some (true, true, 60) else some (false, true, 55)
                  else none
                else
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
              if q < 68 then
                if q < 66 then
                  if q = 64 then
                    if read then some (true, true, 64) else some (false, true, 74)
                  else none
                else
                  if q = 66 then
                    if read then some (true, false, 54) else some (true, true, 198)
                  else none
              else
                if q < 69 then
                  if q = 68 then
                    if read then some (true, true, 254) else some (false, true, 77)
                  else none
                else
                  if q < 70 then
                    if q = 69 then
                      if read then some (true, true, 31) else some (false, false, 213)
                    else none
                  else
                    if q = 70 then
                      if read then some (true, true, 63) else some (false, true, 41)
                    else none
          else
            if q < 77 then
              if q < 73 then
                if q < 72 then
                  if q = 71 then
                    if read then some (true, true, 80) else some (false, false, 91)
                  else none
                else
                  if q = 72 then
                    if read then some (true, false, 81) else some (false, true, 56)
                  else none
              else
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
                  if q < 83 then
                    if q = 82 then
                      if read then some (false, true, 33) else some (false, true, 49)
                    else none
                  else
                    if q = 83 then
                      if read then some (false, false, 42) else some (false, true, 93)
                    else none
    else
      if q < 144 then
        if q < 107 then
          if q < 96 then
            if q < 91 then
              if q < 88 then
                if q < 87 then
                  if q = 84 then
                    if read then some (true, true, 310) else some (false, true, 53)
                  else none
                else
                  if q = 87 then
                    if read then some (true, true, 21) else some (false, true, 301)
                  else none
              else
                if q < 90 then
                  if q = 88 then
                    if read then some (true, true, 103) else some (false, true, 122)
                  else none
                else
                  if q = 90 then
                    if read then some (true, true, 106) else some (false, true, 105)
                  else none
            else
              if q < 93 then
                if q < 92 then
                  if q = 91 then
                    if read then some (true, true, 81) else some (false, true, 82)
                  else none
                else
                  if q = 92 then
                    if read then some (true, true, 185) else some (false, true, 104)
                  else none
              else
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
            if q < 101 then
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
                  if q < 100 then
                    if q = 99 then
                      if read then some (true, true, 61) else some (false, true, 61)
                    else none
                  else
                    if q = 100 then
                      if read then some (true, true, 164) else some (false, true, 174)
                    else none
            else
              if q < 104 then
                if q < 103 then
                  if q = 101 then
                    if read then some (true, true, 500) else some (false, false, 26)
                  else none
                else
                  if q = 103 then
                    if read then some (false, false, 302) else some (false, true, 108)
                  else none
              else
                if q < 105 then
                  if q = 104 then
                    if read then some (true, true, 124) else some (false, true, 123)
                  else none
                else
                  if q < 106 then
                    if q = 105 then
                      if read then some (true, true, 59) else some (false, true, 72)
                    else none
                  else
                    if q = 106 then
                      if read then some (true, true, 125) else some (false, true, 58)
                    else none
        else
          if q < 124 then
            if q < 111 then
              if q < 109 then
                if q < 108 then
                  if q = 107 then
                    if read then some (true, true, 126) else some (false, true, 21)
                  else none
                else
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
                  if q < 123 then
                    if q = 122 then
                      if read then some (false, false, 1) else some (false, false, 137)
                    else none
                  else
                    if q = 123 then
                      if read then some (true, true, 73) else some (false, true, 39)
                    else none
          else
            if q < 130 then
              if q < 126 then
                if q < 125 then
                  if q = 124 then
                    if read then some (true, true, 138) else some (false, true, 62)
                  else none
                else
                  if q = 125 then
                    if read then some (true, true, 139) else some (false, true, 62)
                  else none
              else
                if q < 127 then
                  if q = 126 then
                    if read then some (false, false, 16) else some (false, true, 71)
                  else none
                else
                  if q < 128 then
                    if q = 127 then
                      if read then some (true, true, 138) else some (false, true, 14)
                    else none
                  else
                    if q = 128 then
                      if read then some (true, true, 141) else some (false, true, 21)
                    else none
            else
              if q < 138 then
                if q < 137 then
                  if q = 130 then
                    if read then some (true, false, 20) else some (false, true, 144)
                  else none
                else
                  if q = 137 then
                    if read then some (true, true, 70) else some (false, true, 30)
                  else none
              else
                if q < 139 then
                  if q = 138 then
                    if read then some (true, false, 130) else some (false, true, 39)
                  else none
                else
                  if q < 141 then
                    if q = 139 then
                      if read then some (false, false, 16) else some (false, true, 190)
                    else none
                  else
                    if q = 141 then
                      if read then some (false, false, 16) else some (false, true, 161)
                    else none
      else
        if q < 310 then
          if q < 194 then
            if q < 174 then
              if q < 164 then
                if q < 161 then
                  if q = 144 then
                    if read then some (false, true, 48) else some (false, true, 24)
                  else none
                else
                  if q = 161 then
                    if read then some (false, true, 32) else some (false, true, 49)
                  else none
              else
                if q < 166 then
                  if q = 164 then
                    if read then some (true, true, 98) else some (false, true, 77)
                  else none
                else
                  if q = 166 then
                    if read then some (true, true, 179) else some (false, true, 19)
                  else none
            else
              if q < 185 then
                if q < 179 then
                  if q = 174 then
                    if read then some (true, true, 28) else some (false, true, 213)
                  else none
                else
                  if q = 179 then
                    if read then some (true, true, 128) else some (false, true, 194)
                  else none
              else
                if q < 188 then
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
            if q < 214 then
              if q < 197 then
                if q < 196 then
                  if q = 194 then
                    if read then some (true, false, 137) else some (false, true, 17)
                  else none
                else
                  if q = 196 then
                    if read then some (true, true, 122) else some (false, true, 77)
                  else none
              else
                if q < 198 then
                  if q = 197 then
                    if read then some (true, true, 130) else some (false, true, 109)
                  else none
                else
                  if q < 213 then
                    if q = 198 then
                      if read then some (true, false, 113) else some (true, false, 40)
                    else none
                  else
                    if q = 213 then
                      if read then some (true, true, 90) else some (false, true, 92)
                    else none
            else
              if q < 221 then
                if q < 217 then
                  if q = 214 then
                    if read then some (true, true, 312) else some (false, true, 188)
                  else none
                else
                  if q = 217 then
                    if read then some (true, true, 196) else some (false, true, 197)
                  else none
              else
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
          if q < 507 then
            if q < 502 then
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
                    if read then some (true, true, 502) else some (false, true, 501)
                  else none
                else
                  if q = 501 then
                    if read then some (true, true, 99) else some (false, true, 19)
                  else none
            else
              if q < 504 then
                if q < 503 then
                  if q = 502 then
                    if read then some (true, true, 1365) else some (false, true, 503)
                  else none
                else
                  if q = 503 then
                    if read then some (true, true, 194) else some (false, true, 504)
                  else none
              else
                if q < 505 then
                  if q = 504 then
                    if read then some (true, true, 508) else some (false, true, 505)
                  else none
                else
                  if q < 506 then
                    if q = 505 then
                      if read then some (true, true, 506) else some (false, true, 104)
                    else none
                  else
                    if q = 506 then
                      if read then some (true, true, 507) else some (false, true, 31)
                    else none
          else
            if q < 512 then
              if q < 509 then
                if q < 508 then
                  if q = 507 then
                    if read then some (true, true, 107) else some (false, true, 104)
                  else none
                else
                  if q = 508 then
                    if read then some (true, true, 518) else some (false, true, 509)
                  else none
              else
                if q < 510 then
                  if q = 509 then
                    if read then some (true, true, 514) else some (false, true, 510)
                  else none
                else
                  if q < 511 then
                    if q = 510 then
                      if read then some (true, true, 512) else some (false, true, 511)
                    else none
                  else
                    if q = 511 then
                      if read then some (true, true, 61) else some (false, true, 19)
                    else none
            else
              if q < 514 then
                if q < 513 then
                  if q = 512 then
                    if read then some (true, true, 513) else some (false, true, 513)
                  else none
                else
                  if q = 513 then
                    if read then some (true, true, 190) else some (false, true, 190)
                  else none
              else
                if q < 515 then
                  if q = 514 then
                    if read then some (true, true, 190) else some (false, true, 515)
                  else none
                else
                  if q < 516 then
                    if q = 515 then
                      if read then some (true, true, 516) else some (false, true, 511)
                    else none
                  else
                    if q = 516 then
                      if read then some (true, true, 517) else some (false, true, 513)
                    else none
  else
    if q < 593 then
      if q < 555 then
        if q < 536 then
          if q < 526 then
            if q < 521 then
              if q < 519 then
                if q < 518 then
                  if q = 517 then
                    if read then some (true, true, 513) else some (false, true, 190)
                  else none
                else
                  if q = 518 then
                    if read then some (true, true, 581) else some (false, true, 519)
                  else none
              else
                if q < 520 then
                  if q = 519 then
                    if read then some (true, true, 523) else some (false, true, 520)
                  else none
                else
                  if q = 520 then
                    if read then some (true, true, 635) else some (false, true, 521)
                  else none
            else
              if q < 523 then
                if q < 522 then
                  if q = 521 then
                    if read then some (true, true, 634) else some (false, true, 19)
                  else none
                else
                  if q = 522 then
                    if read then some (true, true, 99) else some (false, true, 61)
                  else none
              else
                if q < 524 then
                  if q = 523 then
                    if read then some (true, true, 571) else some (false, true, 524)
                  else none
                else
                  if q < 525 then
                    if q = 524 then
                      if read then some (true, true, 525) else some (false, true, 634)
                    else none
                  else
                    if q = 525 then
                      if read then some (true, true, 529) else some (false, true, 526)
                    else none
          else
            if q < 531 then
              if q < 528 then
                if q < 527 then
                  if q = 526 then
                    if read then some (true, true, 527) else some (false, true, 1305)
                  else none
                else
                  if q = 527 then
                    if read then some (true, true, 646) else some (false, true, 528)
                  else none
              else
                if q < 529 then
                  if q = 528 then
                    if read then some (true, true, 90) else some (false, true, 166)
                  else none
                else
                  if q < 530 then
                    if q = 529 then
                      if read then some (true, true, 557) else some (false, true, 530)
                    else none
                  else
                    if q = 530 then
                      if read then some (true, true, 536) else some (false, true, 531)
                    else none
            else
              if q < 533 then
                if q < 532 then
                  if q = 531 then
                    if read then some (true, true, 532) else some (false, true, 166)
                  else none
                else
                  if q = 532 then
                    if read then some (true, true, 535) else some (false, true, 533)
                  else none
              else
                if q < 534 then
                  if q = 533 then
                    if read then some (true, true, 534) else some (false, true, 1307)
                  else none
                else
                  if q < 535 then
                    if q = 534 then
                      if read then some (true, true, 98) else some (false, true, 634)
                    else none
                  else
                    if q = 535 then
                      if read then some (true, true, 636) else some (false, true, 514)
                    else none
        else
          if q < 545 then
            if q < 540 then
              if q < 538 then
                if q < 537 then
                  if q = 536 then
                    if read then some (true, true, 550) else some (false, true, 537)
                  else none
                else
                  if q = 537 then
                    if read then some (true, true, 547) else some (false, true, 538)
                  else none
              else
                if q < 539 then
                  if q = 538 then
                    if read then some (true, true, 544) else some (false, true, 539)
                  else none
                else
                  if q = 539 then
                    if read then some (true, true, 1339) else some (false, true, 19)
                  else none
            else
              if q < 542 then
                if q < 541 then
                  if q = 540 then
                    if read then some (true, true, 648) else some (false, true, 541)
                  else none
                else
                  if q = 541 then
                    if read then some (true, true, 542) else some (false, true, 521)
                  else none
              else
                if q < 543 then
                  if q = 542 then
                    if read then some (true, true, 190) else some (false, true, 511)
                  else none
                else
                  if q < 544 then
                    if q = 543 then
                      if read then some (true, true, 90) else some (false, true, 634)
                    else none
                  else
                    if q = 544 then
                      if read then some (true, true, 637) else some (false, true, 649)
                    else none
          else
            if q < 550 then
              if q < 547 then
                if q < 546 then
                  if q = 545 then
                    if read then some (true, true, 648) else some (false, true, 546)
                  else none
                else
                  if q = 546 then
                    if read then some (true, true, 513) else some (false, true, 511)
                  else none
              else
                if q < 548 then
                  if q = 547 then
                    if read then some (true, true, 548) else some (false, true, 650)
                  else none
                else
                  if q < 549 then
                    if q = 548 then
                      if read then some (true, true, 543) else some (false, true, 549)
                    else none
                  else
                    if q = 549 then
                      if read then some (true, true, 514) else some (false, true, 19)
                    else none
            else
              if q < 552 then
                if q < 551 then
                  if q = 550 then
                    if read then some (true, true, 551) else some (false, true, 651)
                  else none
                else
                  if q = 551 then
                    if read then some (true, true, 553) else some (false, true, 552)
                  else none
              else
                if q < 553 then
                  if q = 552 then
                    if read then some (true, true, 542) else some (false, true, 511)
                  else none
                else
                  if q < 554 then
                    if q = 553 then
                      if read then some (true, true, 555) else some (false, true, 554)
                    else none
                  else
                    if q = 554 then
                      if read then some (true, true, 543) else some (false, true, 1328)
                    else none
      else
        if q < 574 then
          if q < 564 then
            if q < 559 then
              if q < 557 then
                if q < 556 then
                  if q = 555 then
                    if read then some (true, true, 650) else some (false, true, 556)
                  else none
                else
                  if q = 556 then
                    if read then some (true, true, 517) else some (false, true, 511)
                  else none
              else
                if q < 558 then
                  if q = 557 then
                    if read then some (true, true, 558) else some (false, true, 637)
                  else none
                else
                  if q = 558 then
                    if read then some (true, true, 566) else some (false, true, 559)
                  else none
            else
              if q < 561 then
                if q < 560 then
                  if q = 559 then
                    if read then some (true, true, 563) else some (false, true, 638)
                  else none
                else
                  if q = 560 then
                    if read then some (true, true, 521) else some (false, true, 561)
                  else none
              else
                if q < 562 then
                  if q = 561 then
                    if read then some (true, true, 562) else some (false, true, 634)
                  else none
                else
                  if q < 563 then
                    if q = 562 then
                      if read then some (true, true, 514) else some (false, true, 556)
                    else none
                  else
                    if q = 563 then
                      if read then some (true, true, 564) else some (false, true, 635)
                    else none
          else
            if q < 569 then
              if q < 566 then
                if q < 565 then
                  if q = 564 then
                    if read then some (true, true, 565) else some (false, true, 634)
                  else none
                else
                  if q = 565 then
                    if read then some (true, true, 542) else some (false, true, 556)
                  else none
              else
                if q < 567 then
                  if q = 566 then
                    if read then some (true, true, 568) else some (false, true, 567)
                  else none
                else
                  if q < 568 then
                    if q = 567 then
                      if read then some (true, true, 546) else some (false, true, 511)
                    else none
                  else
                    if q = 568 then
                      if read then some (true, true, 570) else some (false, true, 569)
                    else none
            else
              if q < 571 then
                if q < 570 then
                  if q = 569 then
                    if read then some (true, true, 640) else some (false, true, 639)
                  else none
                else
                  if q = 570 then
                    if read then some (true, true, 639) else some (false, true, 556)
                  else none
              else
                if q < 572 then
                  if q = 571 then
                    if read then some (true, true, 573) else some (false, true, 572)
                  else none
                else
                  if q < 573 then
                    if q = 572 then
                      if read then some (true, true, 548) else some (false, true, 510)
                    else none
                  else
                    if q = 573 then
                      if read then some (true, true, 575) else some (false, true, 574)
                    else none
        else
          if q < 583 then
            if q < 578 then
              if q < 576 then
                if q < 575 then
                  if q = 574 then
                    if read then some (true, true, 510) else some (false, true, 521)
                  else none
                else
                  if q = 575 then
                    if read then some (true, true, 578) else some (false, true, 576)
                  else none
              else
                if q < 577 then
                  if q = 576 then
                    if read then some (true, true, 577) else some (false, true, 552)
                  else none
                else
                  if q = 577 then
                    if read then some (true, true, 546) else some (false, true, 640)
                  else none
            else
              if q < 580 then
                if q < 579 then
                  if q = 578 then
                    if read then some (true, true, 580) else some (false, true, 579)
                  else none
                else
                  if q = 579 then
                    if read then some (true, true, 510) else some (false, true, 641)
                  else none
              else
                if q < 581 then
                  if q = 580 then
                    if read then some (true, true, 515) else some (false, true, 634)
                  else none
                else
                  if q < 582 then
                    if q = 581 then
                      if read then some (true, true, 615) else some (false, true, 582)
                    else none
                  else
                    if q = 582 then
                      if read then some (true, true, 604) else some (false, true, 583)
                    else none
          else
            if q < 588 then
              if q < 585 then
                if q < 584 then
                  if q = 583 then
                    if read then some (true, true, 594) else some (false, true, 584)
                  else none
                else
                  if q = 584 then
                    if read then some (true, true, 585) else some (false, true, 19)
                  else none
              else
                if q < 586 then
                  if q = 585 then
                    if read then some (true, true, 586) else some (false, true, 640)
                  else none
                else
                  if q < 587 then
                    if q = 586 then
                      if read then some (true, true, 591) else some (false, true, 587)
                    else none
                  else
                    if q = 587 then
                      if read then some (true, true, 589) else some (false, true, 588)
                    else none
            else
              if q < 590 then
                if q < 589 then
                  if q = 588 then
                    if read then some (true, true, 639) else some (false, true, 19)
                  else none
                else
                  if q = 589 then
                    if read then some (true, true, 590) else some (false, true, 515)
                  else none
              else
                if q < 591 then
                  if q = 590 then
                    if read then some (true, true, 90) else some (false, true, 511)
                  else none
                else
                  if q < 592 then
                    if q = 591 then
                      if read then some (true, true, 593) else some (false, true, 592)
                    else none
                  else
                    if q = 592 then
                      if read then some (true, true, 515) else some (false, true, 556)
                    else none
    else
      if q < 631 then
        if q < 612 then
          if q < 602 then
            if q < 597 then
              if q < 595 then
                if q < 594 then
                  if q = 593 then
                    if read then some (true, true, 543) else some (false, true, 515)
                  else none
                else
                  if q = 594 then
                    if read then some (true, true, 596) else some (false, true, 595)
                  else none
              else
                if q < 596 then
                  if q = 595 then
                    if read then some (true, true, 166) else some (false, true, 634)
                  else none
                else
                  if q = 596 then
                    if read then some (true, true, 599) else some (false, true, 652)
                  else none
            else
              if q < 599 then
                if q < 598 then
                  if q = 597 then
                    if read then some (true, true, 648) else some (false, true, 598)
                  else none
                else
                  if q = 598 then
                    if read then some (true, true, 637) else some (false, true, 166)
                  else none
              else
                if q < 600 then
                  if q = 599 then
                    if read then some (true, true, 600) else some (false, true, 642)
                  else none
                else
                  if q < 601 then
                    if q = 600 then
                      if read then some (true, true, 602) else some (false, true, 601)
                    else none
                  else
                    if q = 601 then
                      if read then some (true, true, 12) else some (false, true, 528)
                    else none
          else
            if q < 607 then
              if q < 604 then
                if q < 603 then
                  if q = 602 then
                    if read then some (true, true, 654) else some (false, true, 603)
                  else none
                else
                  if q = 603 then
                    if read then some (true, true, 543) else some (false, true, 528)
                  else none
              else
                if q < 605 then
                  if q = 604 then
                    if read then some (true, true, 608) else some (false, true, 655)
                  else none
                else
                  if q < 606 then
                    if q = 605 then
                      if read then some (true, true, 606) else some (false, true, 1306)
                    else none
                  else
                    if q = 606 then
                      if read then some (true, true, 607) else some (false, true, 543)
                    else none
            else
              if q < 609 then
                if q < 608 then
                  if q = 607 then
                    if read then some (true, true, 1337) else some (false, true, 542)
                  else none
                else
                  if q = 608 then
                    if read then some (true, true, 613) else some (false, true, 609)
                  else none
              else
                if q < 610 then
                  if q = 609 then
                    if read then some (true, true, 610) else some (false, true, 542)
                  else none
                else
                  if q < 611 then
                    if q = 610 then
                      if read then some (true, true, 1329) else some (false, true, 611)
                    else none
                  else
                    if q = 611 then
                      if read then some (true, true, 612) else some (false, true, 1319)
                    else none
        else
          if q < 621 then
            if q < 616 then
              if q < 614 then
                if q < 613 then
                  if q = 612 then
                    if read then some (true, true, 98) else some (false, true, 546)
                  else none
                else
                  if q = 613 then
                    if read then some (true, true, 614) else some (false, true, 648)
                  else none
              else
                if q < 615 then
                  if q = 614 then
                    if read then some (true, true, 548) else some (false, true, 643)
                  else none
                else
                  if q = 615 then
                    if read then some (true, true, 645) else some (false, true, 616)
                  else none
            else
              if q < 618 then
                if q < 617 then
                  if q = 616 then
                    if read then some (true, true, 620) else some (false, true, 644)
                  else none
                else
                  if q = 617 then
                    if read then some (true, true, 618) else some (false, true, 548)
                  else none
              else
                if q < 619 then
                  if q = 618 then
                    if read then some (true, true, 619) else some (false, true, 534)
                  else none
                else
                  if q < 620 then
                    if q = 619 then
                      if read then some (true, true, 554) else some (false, true, 552)
                    else none
                  else
                    if q = 620 then
                      if read then some (true, true, 625) else some (false, true, 621)
                    else none
          else
            if q < 626 then
              if q < 623 then
                if q < 622 then
                  if q = 621 then
                    if read then some (true, true, 656) else some (false, true, 622)
                  else none
                else
                  if q = 622 then
                    if read then some (true, true, 542) else some (false, true, 166)
                  else none
              else
                if q < 624 then
                  if q = 623 then
                    if read then some (true, true, 543) else some (false, true, 624)
                  else none
                else
                  if q < 625 then
                    if q = 624 then
                      if read then some (true, true, 634) else some (false, true, 546)
                    else none
                  else
                    if q = 625 then
                      if read then some (true, true, 623) else some (false, true, 626)
                    else none
            else
              if q < 628 then
                if q < 627 then
                  if q = 626 then
                    if read then some (true, true, 12) else some (false, true, 622)
                  else none
                else
                  if q = 627 then
                    if read then some (true, true, 628) else some (false, true, 619)
                  else none
              else
                if q < 629 then
                  if q = 628 then
                    if read then some (true, true, 630) else some (false, true, 629)
                  else none
                else
                  if q < 630 then
                    if q = 629 then
                      if read then some (true, true, 648) else some (false, true, 634)
                    else none
                  else
                    if q = 630 then
                      if read then some (true, true, 633) else some (false, true, 631)
                    else none
      else
        if q < 650 then
          if q < 640 then
            if q < 635 then
              if q < 633 then
                if q < 632 then
                  if q = 631 then
                    if read then some (true, true, 632) else some (false, true, 1307)
                  else none
                else
                  if q = 632 then
                    if read then some (true, true, 511) else some (false, true, 19)
                  else none
              else
                if q < 634 then
                  if q = 633 then
                    if read then some (true, true, 590) else some (false, true, 588)
                  else none
                else
                  if q = 634 then
                    if read then some (true, true, 522) else some (false, true, 90)
                  else none
            else
              if q < 637 then
                if q < 636 then
                  if q = 635 then
                    if read then some (true, true, 514) else some (false, true, 90)
                  else none
                else
                  if q = 636 then
                    if read then some (true, true, 647) else some (false, true, 90)
                  else none
              else
                if q < 638 then
                  if q = 637 then
                    if read then some (true, true, 634) else some (false, true, 12)
                  else none
                else
                  if q < 639 then
                    if q = 638 then
                      if read then some (true, true, 560) else some (false, true, 90)
                    else none
                  else
                    if q = 639 then
                      if read then some (true, true, 634) else some (false, true, 90)
                    else none
          else
            if q < 645 then
              if q < 642 then
                if q < 641 then
                  if q = 640 then
                    if read then some (true, true, 511) else some (false, true, 90)
                  else none
                else
                  if q = 641 then
                    if read then some (true, true, 543) else some (false, true, 90)
                  else none
              else
                if q < 643 then
                  if q = 642 then
                    if read then some (true, true, 653) else some (false, true, 90)
                  else none
                else
                  if q < 644 then
                    if q = 643 then
                      if read then some (true, true, 98) else some (false, true, 90)
                    else none
                  else
                    if q = 644 then
                      if read then some (true, true, 617) else some (false, true, 12)
                    else none
            else
              if q < 647 then
                if q < 646 then
                  if q = 645 then
                    if read then some (true, true, 627) else some (false, true, 12)
                  else none
                else
                  if q = 646 then
                    if read then some (true, true, 12) else some (false, true, 98)
                  else none
              else
                if q < 648 then
                  if q = 647 then
                    if read then some (true, true, 634) else some (false, true, 98)
                  else none
                else
                  if q < 649 then
                    if q = 648 then
                      if read then some (true, true, 543) else some (false, true, 646)
                    else none
                  else
                    if q = 649 then
                      if read then some (true, true, 545) else some (false, true, 647)
                    else none
        else
          if q < 1301 then
            if q < 654 then
              if q < 652 then
                if q < 651 then
                  if q = 650 then
                    if read then some (true, true, 1301) else some (false, true, 646)
                  else none
                else
                  if q = 651 then
                    if read then some (true, true, 650) else some (false, true, 647)
                  else none
              else
                if q < 653 then
                  if q = 652 then
                    if read then some (true, true, 597) else some (false, true, 647)
                  else none
                else
                  if q = 653 then
                    if read then some (true, true, 534) else some (false, true, 646)
                  else none
            else
              if q < 656 then
                if q < 655 then
                  if q = 654 then
                    if read then some (true, true, 595) else some (false, true, 646)
                  else none
                else
                  if q = 655 then
                    if read then some (true, true, 605) else some (false, true, 1337)
                  else none
              else
                if q < 657 then
                  if q = 656 then
                    if read then some (true, true, 634) else some (false, true, 657)
                  else none
                else
                  if q < 1300 then
                    if q = 657 then
                      if read then some (true, true, 623) else some (false, true, 98)
                    else none
                  else
                    if q = 1300 then
                      if read then some (true, true, 61) else some (false, true, 90)
                    else none
          else
            if q < 1328 then
              if q < 1306 then
                if q < 1305 then
                  if q = 1301 then
                    if read then some (true, true, 61) else some (false, true, 1300)
                  else none
                else
                  if q = 1305 then
                    if read then some (true, true, 1307) else some (false, false, 1339)
                  else none
              else
                if q < 1307 then
                  if q = 1306 then
                    if read then some (true, true, 1307) else some (false, true, 166)
                  else none
                else
                  if q < 1319 then
                    if q = 1307 then
                      if read then some (true, true, 90) else some (false, false, 1329)
                    else none
                  else
                    if q = 1319 then
                      if read then some (true, true, 639) else some (false, true, 12)
                    else none
            else
              if q < 1337 then
                if q < 1329 then
                  if q = 1328 then
                    if read then some (true, true, 546) else some (false, true, 90)
                  else none
                else
                  if q = 1329 then
                    if read then some (true, true, 1319) else some (false, true, 1328)
                  else none
              else
                if q < 1339 then
                  if q = 1337 then
                    if read then some (true, true, 90) else some (false, true, 98)
                  else none
                else
                  if q < 1365 then
                    if q = 1339 then
                      if read then some (true, true, 540) else some (false, true, 1337)
                    else none
                  else
                    if q = 1365 then
                      if read then some (false, false, 302) else some (false, true, 221)
                    else none

def blank : Conf := ⟨74, [], []⟩

def label (q : Fin 304) : Nat :=
  match q.val with
  | 0 => 74
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 15
  | 16 => 16
  | 17 => 17
  | 18 => 18
  | 19 => 19
  | 20 => 20
  | 21 => 21
  | 22 => 22
  | 23 => 23
  | 24 => 24
  | 25 => 25
  | 26 => 26
  | 27 => 27
  | 28 => 28
  | 29 => 29
  | 30 => 30
  | 31 => 31
  | 32 => 32
  | 33 => 33
  | 34 => 34
  | 35 => 35
  | 36 => 36
  | 37 => 38
  | 38 => 39
  | 39 => 40
  | 40 => 41
  | 41 => 42
  | 42 => 43
  | 43 => 44
  | 44 => 45
  | 45 => 46
  | 46 => 47
  | 47 => 48
  | 48 => 49
  | 49 => 51
  | 50 => 53
  | 51 => 54
  | 52 => 55
  | 53 => 56
  | 54 => 57
  | 55 => 58
  | 56 => 59
  | 57 => 60
  | 58 => 61
  | 59 => 62
  | 60 => 63
  | 61 => 64
  | 62 => 66
  | 63 => 68
  | 64 => 69
  | 65 => 70
  | 66 => 71
  | 67 => 72
  | 68 => 73
  | 69 => 75
  | 70 => 77
  | 71 => 80
  | 72 => 81
  | 73 => 82
  | 74 => 83
  | 75 => 84
  | 76 => 87
  | 77 => 88
  | 78 => 90
  | 79 => 91
  | 80 => 92
  | 81 => 93
  | 82 => 94
  | 83 => 95
  | 84 => 96
  | 85 => 97
  | 86 => 98
  | 87 => 99
  | 88 => 100
  | 89 => 101
  | 90 => 103
  | 91 => 104
  | 92 => 105
  | 93 => 106
  | 94 => 107
  | 95 => 108
  | 96 => 109
  | 97 => 110
  | 98 => 111
  | 99 => 113
  | 100 => 114
  | 101 => 122
  | 102 => 123
  | 103 => 124
  | 104 => 125
  | 105 => 126
  | 106 => 127
  | 107 => 128
  | 108 => 130
  | 109 => 137
  | 110 => 138
  | 111 => 139
  | 112 => 141
  | 113 => 144
  | 114 => 161
  | 115 => 164
  | 116 => 166
  | 117 => 174
  | 118 => 179
  | 119 => 185
  | 120 => 188
  | 121 => 190
  | 122 => 194
  | 123 => 196
  | 124 => 197
  | 125 => 198
  | 126 => 213
  | 127 => 214
  | 128 => 217
  | 129 => 221
  | 130 => 301
  | 131 => 302
  | 132 => 310
  | 133 => 312
  | 134 => 500
  | 135 => 501
  | 136 => 502
  | 137 => 503
  | 138 => 504
  | 139 => 505
  | 140 => 506
  | 141 => 507
  | 142 => 508
  | 143 => 509
  | 144 => 510
  | 145 => 511
  | 146 => 512
  | 147 => 513
  | 148 => 514
  | 149 => 515
  | 150 => 516
  | 151 => 517
  | 152 => 518
  | 153 => 519
  | 154 => 520
  | 155 => 521
  | 156 => 522
  | 157 => 523
  | 158 => 524
  | 159 => 525
  | 160 => 526
  | 161 => 527
  | 162 => 528
  | 163 => 529
  | 164 => 530
  | 165 => 531
  | 166 => 532
  | 167 => 533
  | 168 => 534
  | 169 => 535
  | 170 => 536
  | 171 => 537
  | 172 => 538
  | 173 => 539
  | 174 => 540
  | 175 => 541
  | 176 => 542
  | 177 => 543
  | 178 => 544
  | 179 => 545
  | 180 => 546
  | 181 => 547
  | 182 => 548
  | 183 => 549
  | 184 => 550
  | 185 => 551
  | 186 => 552
  | 187 => 553
  | 188 => 554
  | 189 => 555
  | 190 => 556
  | 191 => 557
  | 192 => 558
  | 193 => 559
  | 194 => 560
  | 195 => 561
  | 196 => 562
  | 197 => 563
  | 198 => 564
  | 199 => 565
  | 200 => 566
  | 201 => 567
  | 202 => 568
  | 203 => 569
  | 204 => 570
  | 205 => 571
  | 206 => 572
  | 207 => 573
  | 208 => 574
  | 209 => 575
  | 210 => 576
  | 211 => 577
  | 212 => 578
  | 213 => 579
  | 214 => 580
  | 215 => 581
  | 216 => 582
  | 217 => 583
  | 218 => 584
  | 219 => 585
  | 220 => 586
  | 221 => 587
  | 222 => 588
  | 223 => 589
  | 224 => 590
  | 225 => 591
  | 226 => 592
  | 227 => 593
  | 228 => 594
  | 229 => 595
  | 230 => 596
  | 231 => 597
  | 232 => 598
  | 233 => 599
  | 234 => 600
  | 235 => 601
  | 236 => 602
  | 237 => 603
  | 238 => 604
  | 239 => 605
  | 240 => 606
  | 241 => 607
  | 242 => 608
  | 243 => 609
  | 244 => 610
  | 245 => 611
  | 246 => 612
  | 247 => 613
  | 248 => 614
  | 249 => 615
  | 250 => 616
  | 251 => 617
  | 252 => 618
  | 253 => 619
  | 254 => 620
  | 255 => 621
  | 256 => 622
  | 257 => 623
  | 258 => 624
  | 259 => 625
  | 260 => 626
  | 261 => 627
  | 262 => 628
  | 263 => 629
  | 264 => 630
  | 265 => 631
  | 266 => 632
  | 267 => 633
  | 268 => 634
  | 269 => 635
  | 270 => 636
  | 271 => 637
  | 272 => 638
  | 273 => 639
  | 274 => 640
  | 275 => 641
  | 276 => 642
  | 277 => 643
  | 278 => 644
  | 279 => 645
  | 280 => 646
  | 281 => 647
  | 282 => 648
  | 283 => 649
  | 284 => 650
  | 285 => 651
  | 286 => 652
  | 287 => 653
  | 288 => 654
  | 289 => 655
  | 290 => 656
  | 291 => 657
  | 292 => 1300
  | 293 => 1301
  | 294 => 1305
  | 295 => 1306
  | 296 => 1307
  | 297 => 1319
  | 298 => 1328
  | 299 => 1329
  | 300 => 1337
  | 301 => 1339
  | 302 => 1365
  | _ => 254

end Native

namespace Calculus
open M6.Source.Cantor

def comp (a b : Nat) : Nat := 4 * pair a b
def pairCode (a b : Nat) : Nat := 4 * pair a b + 3
def sumCode (a b : Nat) : Nat := 4 * pair a b + 2
def imp (a b : Nat) : Nat := 4 * pair a b
def eqCode (a b : Nat) : Nat := 4 * pair a b + 3

def axioms (a b c : Nat) : List Nat :=
  [ (eqCode (comp 17 (pairCode 25 0)) 25),
    (eqCode (comp (comp a b) c) (comp a (comp b c))),
    (eqCode (comp a 25) a),
    (eqCode (comp 0 a) 0),
    (eqCode (comp 5 (pairCode a b)) a),
    (eqCode (comp 9 (pairCode a b)) b),
    (eqCode (comp (sumCode a b) (pairCode 0 25)) a),
    (eqCode (comp (sumCode a b) (pairCode (comp 1 5) 9)) (comp 13 (pairCode (sumCode a b) b))),
    (eqCode (comp 13 (pairCode 25 0)) 25),
    (eqCode (comp 13 (pairCode 5 (comp 1 9))) (comp 1 13)),
    (eqCode (comp 17 (pairCode 0 25)) 0),
    (eqCode (comp 17 (pairCode (comp 1 5) (comp 1 9))) 17),
    (eqCode (comp 21 0) (comp 1 0)),
    (eqCode (comp 21 1) (comp 13 (pairCode 21 21))),
    (imp (eqCode c a) (imp (eqCode c b) (eqCode a b))),
    (imp (eqCode a b) (eqCode (comp a c) (comp b c))),
    (imp (eqCode a b) (eqCode (comp c a) (comp c b))),
    (imp (eqCode (comp 5 a) (comp 5 b)) (imp (eqCode (comp 9 a) (comp 9 b)) (eqCode a b))),
    (imp (eqCode (comp a (pairCode 0 25)) (comp b (pairCode 0 25))) (imp (eqCode (comp a (pairCode (comp 1 5) 9)) (comp c (pairCode 5 (pairCode a 9)))) (imp (eqCode (comp c (pairCode 5 (pairCode b 9))) (comp b (pairCode (comp 1 5) 9))) (eqCode a b)))) ]

inductive Derivation : Nat → Type where
  | zero : Derivation 0
  | dummy : Derivation 2
  | axiom (a b c : Nat) {f : Nat} : f ∈ axioms a b c → Derivation f
  | bridge : Derivation (imp (eqCode 0 (comp 1 0)) 1)
  | mp {a b : Nat} : Derivation a → Derivation (imp a b) → Derivation b

end Calculus
end EFA303

namespace EFA1

inductive Term where
  | zero
  | var (index : Nat)
  | succ (t : Term)
  | add (a b : Term)
  | mul (a b : Term)
  | pow (a b : Term)
  deriving DecidableEq, Repr

inductive Formula where
  | falsum
  | eq (a b : Term)
  | lt (a b : Term)
  | imp (a b : Formula)
  | all (index : Nat) (body : Formula)
  deriving DecidableEq, Repr

def termVars : Term → List Nat
  | .zero => []
  | .var i => [i]
  | .succ t => termVars t
  | .add a b | .mul a b | .pow a b => termVars a ++ termVars b

def freeVars : Formula → List Nat
  | .falsum => []
  | .eq a b | .lt a b => termVars a ++ termVars b
  | .imp a b => freeVars a ++ freeVars b
  | .all i a => (freeVars a).filter (fun j => j != i)

def substTerm (t : Term) (x : Nat) (u : Term) : Term :=
  match t with
  | .zero => .zero
  | .var i => if i = x then u else .var i
  | .succ a => .succ (substTerm a x u)
  | .add a b => .add (substTerm a x u) (substTerm b x u)
  | .mul a b => .mul (substTerm a x u) (substTerm b x u)
  | .pow a b => .pow (substTerm a x u) (substTerm b x u)

def hasNat (i : Nat) : List Nat → Bool
  | [] => false
  | j :: js => i == j || hasNat i js

def subst? (f : Formula) (x : Nat) (u : Term) : Option Formula :=
  match f with
  | .falsum => some .falsum
  | .eq a b => some (.eq (substTerm a x u) (substTerm b x u))
  | .lt a b => some (.lt (substTerm a x u) (substTerm b x u))
  | .imp a b => do return .imp (← subst? a x u) (← subst? b x u)
  | .all i a =>
      if i == x || !(hasNat x (freeVars a)) then some (.all i a)
      else if hasNat i (termVars u) then none
      else do return .all i (← subst? a x u)

inductive Bounded : Formula → Prop where
  | falsum : Bounded .falsum
  | eq (a b : Term) : Bounded (.eq a b)
  | lt (a b : Term) : Bounded (.lt a b)
  | imp {a b : Formula} : Bounded a → Bounded b → Bounded (.imp a b)
  | all (i : Nat) (t : Term) {a : Formula} :
      i ∉ termVars t → Bounded a → Bounded (.all i (.imp (.lt (.var i) t) a))

def neg (a : Formula) : Formula := .imp a .falsum
def conj (a b : Formula) : Formula := neg (.imp a (neg b))
def iffFormula (a b : Formula) : Formula := conj (.imp a b) (.imp b a)
def existsFormula (i : Nat) (a : Formula) : Formula := neg (.all i (neg a))

def arithmeticAxioms : List Formula :=
  let x := Term.var 0
  let y := Term.var 1
  let z := Term.var 2
  [ neg (.eq (.succ x) .zero),
    .imp (.eq (.succ x) (.succ y)) (.eq x y),
    .eq (.add x .zero) x,
    .eq (.add x (.succ y)) (.succ (.add x y)),
    .eq (.mul x .zero) .zero,
    .eq (.mul x (.succ y)) (.add (.mul x y) x),
    .eq (.pow x .zero) (.succ .zero),
    .eq (.pow x (.succ y)) (.mul (.pow x y) x),
    iffFormula (.lt x y) (existsFormula 2 (.eq (.add x (.succ z)) y)) ]

inductive Derivation : Formula → Type where
  | arithmetic {a : Formula} : a ∈ arithmeticAxioms → Derivation a
  | inductionSchema (i : Nat) (a base step : Formula) :
      Bounded a →
      subst? a i .zero = some base →
      subst? a i (.succ (.var i)) = some step →
      Derivation (.imp base (.imp (.all i (.imp a step)) (.all i a)))
  | k (a b : Formula) : Derivation (.imp a (.imp b a))
  | s (a b c : Formula) :
      Derivation (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | dne (a : Formula) : Derivation (.imp (neg (neg a)) a)
  | instantiate (i : Nat) (a result : Formula) (t : Term) :
      subst? a i t = some result → Derivation (.imp (.all i a) result)
  | exportImp (i : Nat) (a b : Formula) :
      i ∉ freeVars a → Derivation (.imp (.all i (.imp a b)) (.imp a (.all i b)))
  | reflexive (t : Term) : Derivation (.eq t t)
  | leibniz (i : Nat) (a leftInstance rightInstance : Formula) (t u : Term) :
      subst? a i t = some leftInstance → subst? a i u = some rightInstance →
      Derivation (.imp (.eq t u) (.imp leftInstance rightInstance))
  | mp {a b : Formula} : Derivation a → Derivation (.imp a b) → Derivation b
  | generalize (i : Nat) {a : Formula} : Derivation a → Derivation (.all i a)

end EFA1
