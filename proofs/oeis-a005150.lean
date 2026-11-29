import OMAStatements.S_oeis_a005150

-- Conjectures: Bill McEachen and Ya-Ping Lu, OEIS A005150. Statement: @jrflga.
-- Conway atom data: https://en.wikipedia.org/wiki/Look-and-say_sequence#Cosmological_decay
-- Proof: @my-other-github-account (Hermes), https://github.com/my-other-github-account/oeis-a005150-proof
-- Atoms.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def atom : ℕ → List ℕ
  | 0 => [2, 2]
  | 1 => [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 2 => [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 3 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 4 => [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 5 => [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 6 => [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 7 => [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 8 => [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 9 => [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 10 => [1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 11 => [3, 1, 1, 3, 3, 2, 2, 1, 1, 2]
  | 12 => [1, 1, 1, 3, 2, 2, 2, 1, 1, 2]
  | 13 => [1, 3, 2, 2, 1, 1, 2]
  | 14 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2]
  | 15 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 2]
  | 16 => [1, 3, 2, 1, 1, 2]
  | 17 => [3, 1, 1, 2]
  | 18 => [1, 1, 1, 2]
  | 19 => [1, 2]
  | 20 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2]
  | 21 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 1, 1, 2]
  | 22 => [1, 3, 2, 1, 1, 3, 1, 2]
  | 23 => [3, 1, 1, 3, 2]
  | 24 => [1, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2]
  | 25 => [1, 3, 1, 2, 2, 1, 1, 2]
  | 26 => [3, 2, 1, 1, 2]
  | 27 => [1, 1, 1, 3, 3, 1, 1, 2]
  | 28 => [1, 3, 1, 1, 1, 2]
  | 29 => [3, 1, 2]
  | 30 => [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 3, 2]
  | 31 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 2, 2, 2]
  | 32 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 2]
  | 33 => [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2]
  | 34 => [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2]
  | 35 => [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2]
  | 36 => [1, 3, 2, 1, 1, 2, 2, 1, 1, 2]
  | 37 => [3, 1, 1, 2, 1, 1, 2]
  | 38 => [1, 1, 1, 2, 1, 3, 3]
  | 39 => [1, 2, 3, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1]
  | 40 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1]
  | 41 => [1, 3, 2, 1, 1, 3, 2, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1]
  | 42 => [3, 1, 1, 3, 2, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1]
  | 43 => [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1]
  | 44 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1]
  | 45 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1]
  | 46 => [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1]
  | 47 => [3, 1, 1, 3, 1, 1, 2, 2, 1, 1]
  | 48 => [1, 1, 1, 3, 1, 2, 2, 1]
  | 49 => [1, 3, 2, 1, 1]
  | 50 => [3, 1, 1, 2, 2, 2, 1]
  | 51 => [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 1, 1]
  | 52 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1]
  | 53 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1]
  | 54 => [1, 3, 2, 1, 1, 3, 2, 1]
  | 55 => [3, 1, 1, 3, 1, 1]
  | 56 => [1, 1, 1, 3, 1]
  | 57 => [1, 3, 2, 1, 1, 3, 3, 1, 1, 2]
  | 58 => [3, 1, 1, 3, 1, 1, 1, 2]
  | 59 => [1, 1, 1, 3, 1, 2]
  | 60 => [1, 3, 2]
  | 61 => [3, 1, 1, 3, 3, 2]
  | 62 => [1, 1, 1, 3, 2, 2, 2]
  | 63 => [1, 3, 2, 2, 1, 1, 3, 3, 1, 1, 2]
  | 64 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2]
  | 65 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2]
  | 66 => [1, 3, 2, 1, 1, 3, 2]
  | 67 => [3, 1, 1, 3, 1, 1, 2, 2, 2]
  | 68 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 1, 1, 2]
  | 69 => [1, 3, 2, 1, 1, 3, 1, 1, 1, 2]
  | 70 => [3, 1, 1, 3, 1, 2]
  | 71 => [1, 1, 1, 3, 2]
  | 72 => [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 73 => [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 74 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 75 => [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 76 => [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 77 => [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 78 => [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 79 => [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 80 => [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 81 => [1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 82 => [3, 1, 1, 3, 3, 2, 2, 1, 1, 3]
  | 83 => [1, 1, 1, 3, 2, 2, 2, 1, 1, 3]
  | 84 => [1, 3, 2, 2, 1, 1, 3]
  | 85 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3]
  | 86 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3]
  | 87 => [1, 3, 2, 1, 1, 3]
  | 88 => [3, 1, 1, 3]
  | 89 => [1, 1, 1, 3]
  | 90 => [1, 3]
  | 91 => [3]
  | _ => []
def decay : ℕ → List ℕ
  | 0 => [0]
  | 1 => [71, 90, 0, 19, 2]
  | 2 => [1]
  | 3 => [31, 19, 2]
  | 4 => [3]
  | 5 => [4]
  | 6 => [5]
  | 7 => [6]
  | 8 => [7]
  | 9 => [8]
  | 10 => [9]
  | 11 => [60, 10]
  | 12 => [11]
  | 13 => [12]
  | 14 => [66, 13]
  | 15 => [14]
  | 16 => [15]
  | 17 => [16]
  | 18 => [17]
  | 19 => [18]
  | 20 => [66, 90, 0, 19, 26]
  | 21 => [20]
  | 22 => [21]
  | 23 => [22]
  | 24 => [23, 13]
  | 25 => [24]
  | 26 => [25]
  | 27 => [29, 26]
  | 28 => [27]
  | 29 => [28]
  | 30 => [62, 19, 88, 0, 19, 29]
  | 31 => [66, 30]
  | 32 => [31, 10]
  | 33 => [32]
  | 34 => [33]
  | 35 => [34]
  | 36 => [35]
  | 37 => [36]
  | 38 => [37, 91]
  | 39 => [38, 0, 19, 42]
  | 40 => [67, 39]
  | 41 => [40]
  | 42 => [41]
  | 43 => [62, 19, 42]
  | 44 => [66, 43]
  | 45 => [44]
  | 46 => [45]
  | 47 => [46]
  | 48 => [47]
  | 49 => [48]
  | 50 => [60, 49]
  | 51 => [62, 19, 50]
  | 52 => [66, 51]
  | 53 => [52]
  | 54 => [53]
  | 55 => [54]
  | 56 => [55]
  | 57 => [56, 0, 19, 26]
  | 58 => [57]
  | 59 => [58]
  | 60 => [59]
  | 61 => [60, 19, 29]
  | 62 => [61]
  | 63 => [62, 19, 26]
  | 64 => [66, 63]
  | 65 => [64]
  | 66 => [65]
  | 67 => [66, 60]
  | 68 => [67, 19, 26]
  | 69 => [68]
  | 70 => [69]
  | 71 => [70]
  | 72 => [71, 90, 0, 19, 73]
  | 73 => [72]
  | 74 => [31, 19, 73]
  | 75 => [74]
  | 76 => [75]
  | 77 => [76]
  | 78 => [77]
  | 79 => [78]
  | 80 => [79]
  | 81 => [80]
  | 82 => [60, 81]
  | 83 => [82]
  | 84 => [83]
  | 85 => [66, 84]
  | 86 => [85]
  | 87 => [86]
  | 88 => [87]
  | 89 => [88]
  | 90 => [89]
  | 91 => [90]
  | _ => []
theorem seed8 : (Nat.digits 10 (a 8)).reverse = [71, 49].flatMap atom := by decide +kernel
theorem step0 : describe (atom 0) = (decay 0).flatMap atom := by decide +kernel
theorem step1 : describe (atom 1) = (decay 1).flatMap atom := by decide +kernel
theorem step2 : describe (atom 2) = (decay 2).flatMap atom := by decide +kernel
theorem step3 : describe (atom 3) = (decay 3).flatMap atom := by decide +kernel
theorem step4 : describe (atom 4) = (decay 4).flatMap atom := by decide +kernel
theorem step5 : describe (atom 5) = (decay 5).flatMap atom := by decide +kernel
theorem step6 : describe (atom 6) = (decay 6).flatMap atom := by decide +kernel
theorem step7 : describe (atom 7) = (decay 7).flatMap atom := by decide +kernel
theorem step8 : describe (atom 8) = (decay 8).flatMap atom := by decide +kernel
theorem step9 : describe (atom 9) = (decay 9).flatMap atom := by decide +kernel
theorem step10 : describe (atom 10) = (decay 10).flatMap atom := by decide +kernel
theorem step11 : describe (atom 11) = (decay 11).flatMap atom := by decide +kernel
theorem step12 : describe (atom 12) = (decay 12).flatMap atom := by decide +kernel
theorem step13 : describe (atom 13) = (decay 13).flatMap atom := by decide +kernel
theorem step14 : describe (atom 14) = (decay 14).flatMap atom := by decide +kernel
theorem step15 : describe (atom 15) = (decay 15).flatMap atom := by decide +kernel
theorem step16 : describe (atom 16) = (decay 16).flatMap atom := by decide +kernel
theorem step17 : describe (atom 17) = (decay 17).flatMap atom := by decide +kernel
theorem step18 : describe (atom 18) = (decay 18).flatMap atom := by decide +kernel
theorem step19 : describe (atom 19) = (decay 19).flatMap atom := by decide +kernel
theorem step20 : describe (atom 20) = (decay 20).flatMap atom := by decide +kernel
theorem step21 : describe (atom 21) = (decay 21).flatMap atom := by decide +kernel
theorem step22 : describe (atom 22) = (decay 22).flatMap atom := by decide +kernel
theorem step23 : describe (atom 23) = (decay 23).flatMap atom := by decide +kernel
theorem step24 : describe (atom 24) = (decay 24).flatMap atom := by decide +kernel
theorem step25 : describe (atom 25) = (decay 25).flatMap atom := by decide +kernel
theorem step26 : describe (atom 26) = (decay 26).flatMap atom := by decide +kernel
theorem step27 : describe (atom 27) = (decay 27).flatMap atom := by decide +kernel
theorem step28 : describe (atom 28) = (decay 28).flatMap atom := by decide +kernel
theorem step29 : describe (atom 29) = (decay 29).flatMap atom := by decide +kernel
theorem step30 : describe (atom 30) = (decay 30).flatMap atom := by decide +kernel
theorem step31 : describe (atom 31) = (decay 31).flatMap atom := by decide +kernel
theorem step32 : describe (atom 32) = (decay 32).flatMap atom := by decide +kernel
theorem step33 : describe (atom 33) = (decay 33).flatMap atom := by decide +kernel
theorem step34 : describe (atom 34) = (decay 34).flatMap atom := by decide +kernel
theorem step35 : describe (atom 35) = (decay 35).flatMap atom := by decide +kernel
theorem step36 : describe (atom 36) = (decay 36).flatMap atom := by decide +kernel
theorem step37 : describe (atom 37) = (decay 37).flatMap atom := by decide +kernel
theorem step38 : describe (atom 38) = (decay 38).flatMap atom := by decide +kernel
theorem step39 : describe (atom 39) = (decay 39).flatMap atom := by decide +kernel
theorem step40 : describe (atom 40) = (decay 40).flatMap atom := by decide +kernel
theorem step41 : describe (atom 41) = (decay 41).flatMap atom := by decide +kernel
theorem step42 : describe (atom 42) = (decay 42).flatMap atom := by decide +kernel
theorem step43 : describe (atom 43) = (decay 43).flatMap atom := by decide +kernel
theorem step44 : describe (atom 44) = (decay 44).flatMap atom := by decide +kernel
theorem step45 : describe (atom 45) = (decay 45).flatMap atom := by decide +kernel
theorem step46 : describe (atom 46) = (decay 46).flatMap atom := by decide +kernel
theorem step47 : describe (atom 47) = (decay 47).flatMap atom := by decide +kernel
theorem step48 : describe (atom 48) = (decay 48).flatMap atom := by decide +kernel
theorem step49 : describe (atom 49) = (decay 49).flatMap atom := by decide +kernel
theorem step50 : describe (atom 50) = (decay 50).flatMap atom := by decide +kernel
theorem step51 : describe (atom 51) = (decay 51).flatMap atom := by decide +kernel
theorem step52 : describe (atom 52) = (decay 52).flatMap atom := by decide +kernel
theorem step53 : describe (atom 53) = (decay 53).flatMap atom := by decide +kernel
theorem step54 : describe (atom 54) = (decay 54).flatMap atom := by decide +kernel
theorem step55 : describe (atom 55) = (decay 55).flatMap atom := by decide +kernel
theorem step56 : describe (atom 56) = (decay 56).flatMap atom := by decide +kernel
theorem step57 : describe (atom 57) = (decay 57).flatMap atom := by decide +kernel
theorem step58 : describe (atom 58) = (decay 58).flatMap atom := by decide +kernel
theorem step59 : describe (atom 59) = (decay 59).flatMap atom := by decide +kernel
theorem step60 : describe (atom 60) = (decay 60).flatMap atom := by decide +kernel
theorem step61 : describe (atom 61) = (decay 61).flatMap atom := by decide +kernel
theorem step62 : describe (atom 62) = (decay 62).flatMap atom := by decide +kernel
theorem step63 : describe (atom 63) = (decay 63).flatMap atom := by decide +kernel
theorem step64 : describe (atom 64) = (decay 64).flatMap atom := by decide +kernel
theorem step65 : describe (atom 65) = (decay 65).flatMap atom := by decide +kernel
theorem step66 : describe (atom 66) = (decay 66).flatMap atom := by decide +kernel
theorem step67 : describe (atom 67) = (decay 67).flatMap atom := by decide +kernel
theorem step68 : describe (atom 68) = (decay 68).flatMap atom := by decide +kernel
theorem step69 : describe (atom 69) = (decay 69).flatMap atom := by decide +kernel
theorem step70 : describe (atom 70) = (decay 70).flatMap atom := by decide +kernel
theorem step71 : describe (atom 71) = (decay 71).flatMap atom := by decide +kernel
theorem step72 : describe (atom 72) = (decay 72).flatMap atom := by decide +kernel
theorem step73 : describe (atom 73) = (decay 73).flatMap atom := by decide +kernel
theorem step74 : describe (atom 74) = (decay 74).flatMap atom := by decide +kernel
theorem step75 : describe (atom 75) = (decay 75).flatMap atom := by decide +kernel
theorem step76 : describe (atom 76) = (decay 76).flatMap atom := by decide +kernel
theorem step77 : describe (atom 77) = (decay 77).flatMap atom := by decide +kernel
theorem step78 : describe (atom 78) = (decay 78).flatMap atom := by decide +kernel
theorem step79 : describe (atom 79) = (decay 79).flatMap atom := by decide +kernel
theorem step80 : describe (atom 80) = (decay 80).flatMap atom := by decide +kernel
theorem step81 : describe (atom 81) = (decay 81).flatMap atom := by decide +kernel
theorem step82 : describe (atom 82) = (decay 82).flatMap atom := by decide +kernel
theorem step83 : describe (atom 83) = (decay 83).flatMap atom := by decide +kernel
theorem step84 : describe (atom 84) = (decay 84).flatMap atom := by decide +kernel
theorem step85 : describe (atom 85) = (decay 85).flatMap atom := by decide +kernel
theorem step86 : describe (atom 86) = (decay 86).flatMap atom := by decide +kernel
theorem step87 : describe (atom 87) = (decay 87).flatMap atom := by decide +kernel
theorem step88 : describe (atom 88) = (decay 88).flatMap atom := by decide +kernel
theorem step89 : describe (atom 89) = (decay 89).flatMap atom := by decide +kernel
theorem step90 : describe (atom 90) = (decay 90).flatMap atom := by decide +kernel
theorem step91 : describe (atom 91) = (decay 91).flatMap atom := by decide +kernel
theorem atom_step (i : ℕ) (h : i < 92) : describe (atom i) = (decay i).flatMap atom := by
  interval_cases i <;> first | exact step0 | exact step1 | exact step2 | exact step3 | exact step4 | exact step5 | exact step6 | exact step7 | exact step8 | exact step9 | exact step10 | exact step11 | exact step12 | exact step13 | exact step14 | exact step15 | exact step16 | exact step17 | exact step18 | exact step19 | exact step20 | exact step21 | exact step22 | exact step23 | exact step24 | exact step25 | exact step26 | exact step27 | exact step28 | exact step29 | exact step30 | exact step31 | exact step32 | exact step33 | exact step34 | exact step35 | exact step36 | exact step37 | exact step38 | exact step39 | exact step40 | exact step41 | exact step42 | exact step43 | exact step44 | exact step45 | exact step46 | exact step47 | exact step48 | exact step49 | exact step50 | exact step51 | exact step52 | exact step53 | exact step54 | exact step55 | exact step56 | exact step57 | exact step58 | exact step59 | exact step60 | exact step61 | exact step62 | exact step63 | exact step64 | exact step65 | exact step66 | exact step67 | exact step68 | exact step69 | exact step70 | exact step71 | exact step72 | exact step73 | exact step74 | exact step75 | exact step76 | exact step77 | exact step78 | exact step79 | exact step80 | exact step81 | exact step82 | exact step83 | exact step84 | exact step85 | exact step86 | exact step87 | exact step88 | exact step89 | exact step90 | exact step91
end OMA.S_oeis_a005150

-- Adj.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def allowed : ℕ → ℕ → Bool
 | 0 => fun j => [14, 15, 16, 17, 18, 19, 64, 65, 66].contains j
 | 1 => fun j => [27, 28, 29, 64, 65, 66].contains j
 | 2 => fun j => [27, 28, 29, 64, 65, 66].contains j
 | 3 => fun j => [28, 64, 66].contains j
 | 4 => fun j => [29, 64, 65].contains j
 | 5 => fun j => [27, 65, 66].contains j
 | 6 => fun j => [28, 64, 66].contains j
 | 7 => fun j => [29, 64, 65].contains j
 | 8 => fun j => [27, 65, 66].contains j
 | 9 => fun j => [28, 52, 64, 66].contains j
 | 10 => fun j => [29, 52, 53, 64, 65, 85].contains j
 | 11 => fun j => [27, 53, 54, 65, 66].contains j
 | 12 => fun j => [28, 31, 52, 54, 55, 64, 66].contains j
 | 13 => fun j => [3, 20, 29, 31, 53, 55, 56, 64, 65, 67, 74].contains j
 | 14 => fun j => [21, 27, 56, 65, 68].contains j
 | 15 => fun j => [22, 28, 57, 66, 69].contains j
 | 16 => fun j => [23, 29, 58, 67, 70, 85].contains j
 | 17 => fun j => [24, 27, 40, 59, 71, 86].contains j
 | 18 => fun j => [1, 25, 28, 41, 60, 72, 87].contains j
 | 19 => fun j => [2, 26, 29, 42, 50, 73, 88].contains j
 | 20 => fun j => [60].contains j
 | 21 => fun j => [11].contains j
 | 22 => fun j => [12].contains j
 | 23 => fun j => [13].contains j
 | 24 => fun j => [3, 4, 21, 32, 54, 57, 65, 66, 75].contains j
 | 25 => fun j => [4, 5, 14, 22, 33, 44, 55, 58, 66, 76, 85].contains j
 | 26 => fun j => [5, 6, 14, 15, 23, 34, 45, 56, 59, 77, 86].contains j
 | 27 => fun j => [6, 15, 24].contains j
 | 28 => fun j => [7, 16, 25].contains j
 | 29 => fun j => [8, 17, 26].contains j
 | 30 => fun j => [9, 18].contains j
 | 31 => fun j => [10, 19].contains j
 | 32 => fun j => [86].contains j
 | 33 => fun j => [87].contains j
 | 34 => fun j => [88].contains j
 | 35 => fun j => [89].contains j
 | 36 => fun j => [90].contains j
 | 37 => fun j => [91].contains j
 | 38 => fun j => [0].contains j
 | 39 => fun j => [0].contains j
 | 40 => fun j => [0].contains j
 | 41 => fun j => [0].contains j
 | 42 => fun j => [0].contains j
 | 43 => fun j => [0].contains j
 | 44 => fun j => [0].contains j
 | 45 => fun j => [0].contains j
 | 46 => fun j => [0].contains j
 | 47 => fun j => [0].contains j
 | 48 => fun j => [0].contains j
 | 49 => fun j => [0].contains j
 | 50 => fun j => [0].contains j
 | 51 => fun j => [0].contains j
 | 52 => fun j => [0].contains j
 | 53 => fun j => [0].contains j
 | 54 => fun j => [0].contains j
 | 55 => fun j => [0].contains j
 | 56 => fun j => [0].contains j
 | 57 => fun j => [7, 15, 16, 35, 46, 78].contains j
 | 58 => fun j => [8, 16, 17, 36, 47, 79].contains j
 | 59 => fun j => [9, 17, 18, 37, 48, 80].contains j
 | 60 => fun j => [10, 18, 19, 38, 49, 81].contains j
 | 61 => fun j => [18].contains j
 | 62 => fun j => [19].contains j
 | 63 => fun j => [57, 60, 87].contains j
 | 64 => fun j => [11, 58, 61, 82, 88].contains j
 | 65 => fun j => [12, 59, 62, 83, 89].contains j
 | 66 => fun j => [13, 30, 43, 51, 60, 63, 84, 90].contains j
 | 67 => fun j => [19, 39].contains j
 | 68 => fun j => [46, 87].contains j
 | 69 => fun j => [47, 88].contains j
 | 70 => fun j => [48, 89].contains j
 | 71 => fun j => [49, 90].contains j
 | 72 => fun j => [0].contains j
 | 73 => fun j => [0].contains j
 | 74 => fun j => [0].contains j
 | 75 => fun j => [0].contains j
 | 76 => fun j => [0].contains j
 | 77 => fun j => [0].contains j
 | 78 => fun j => [0].contains j
 | 79 => fun j => [0].contains j
 | 80 => fun j => [0].contains j
 | 81 => fun j => [0].contains j
 | 82 => fun j => [0].contains j
 | 83 => fun j => [0].contains j
 | 84 => fun j => [0].contains j
 | 85 => fun j => [0].contains j
 | 86 => fun j => [0].contains j
 | 87 => fun j => [0].contains j
 | 88 => fun j => [0].contains j
 | 89 => fun j => [0].contains j
 | 90 => fun j => [0].contains j
 | 91 => fun j => [0].contains j
 | _ => fun _ => false
def chain : List ℕ → Bool
 | i :: j :: l => allowed i j && chain (j::l)
 | _ => true
theorem seed_chain : chain [71, 49] = true := by decide +kernel
theorem decay_chain_check : (List.range 92).all (fun i => chain (decay i) && (decay i).all (· < 92) && !(decay i).isEmpty) = true := by decide +kernel
theorem boundary_check : (List.range 92).all (fun i => (List.range 92).all (fun j => !(allowed i j) || ((atom i).getLast? != (atom j).head? && allowed ((decay i).getLast! ) ((decay j).head!)))) = true := by decide +kernel
end OMA.S_oeis_a005150

-- Horner.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def pars : List (List ℕ) := [[0, 1, 20, 30, 39, 57, 72], [2], [1, 3], [4], [5], [6], [7], [8], [9], [10], [11, 32], [12], [13], [14, 24], [15], [16], [17], [18], [19], [1, 3, 20, 30, 30, 39, 43, 51, 57, 61, 63, 68, 72, 74], [21], [22], [23], [24], [25], [26], [20, 27, 57, 63, 68], [28], [29], [27, 30, 61], [31], [3, 32, 74], [33], [34], [35], [36], [37], [38], [39], [40], [41], [42], [39, 43], [44], [45], [46], [47], [48], [49], [50], [51], [52], [53], [54], [55], [56], [57], [58], [59], [60], [11, 50, 61, 67, 82], [62], [30, 43, 51, 63], [64], [65], [66], [14, 20, 31, 44, 52, 64, 67, 85], [40, 68], [69], [70], [71], [1, 72], [73], [72, 74], [75], [76], [77], [78], [79], [80], [81], [82], [83], [84], [85], [86], [87], [88], [30, 89], [90], [1, 20, 72, 91], [38]]
def stepV (v : List ℤ) : List ℤ := pars.map fun l => (l.map fun i => v[i]!).sum
def startV : List ℤ := [13, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 5, 3, 6, 2, 2, 3, 8, 5, 8, 1, 2, 2, 3, 7, 4, 6, 3, 1, 6, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 1, 2, 4, 5, 5, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0]
def plusV (c : ℤ) (v : List ℤ) : List ℤ := List.zipWith (fun x y => x + c*y) (stepV v) startV
def W0 := startV
def W1 : List ℤ := [15, 0, 1, 0, 0, 1, 0, 2, 2, 1, 6, 3, 6, 9, 2, 3, 8, 5, 8, 8, 2, 2, 3, 7, 4, 6, 9, 1, 6, 4, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 2, 4, 5, 5, 9, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0]
theorem hstep0 : plusV (0) W0 = W1 := by decide +kernel
def W2 : List ℤ := [-4, 1, 0, -2, 1, 0, 0, 2, -3, 2, 1, -4, 3, -6, -1, 4, -1, -8, -2, -1, 0, -1, 3, -2, -8, 1, 0, 0, 2, -9, 2, 0, -2, 0, 1, 0, -2, 0, 1, 0, -2, 0, 1, 0, 0, 0, 1, 0, -2, 0, 1, 1, 0, -1, -3, -1, 2, 2, -3, -2, -4, 2, 2, -3, -1, -1, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -2, 2, 2, -3, -2, 0]
theorem hstep1 : plusV (-2) W1 = W2 := by decide +kernel
def W3 : List ℤ := [-25, 0, -1, -1, 0, 0, 0, -3, -2, -3, -8, -7, -12, -21, 0, -5, -14, -18, -11, -11, -3, -1, -6, -14, -13, -8, -13, -4, -11, -8, 0, -4, -2, 1, 0, -2, -2, 1, 0, -2, -2, 1, 0, 0, 0, 1, 0, -2, -2, 1, 1, 0, -3, -5, -5, 0, 0, -5, -10, -12, -10, 0, -4, -9, -11, -14, -20, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -2, -2, 0, 2, -1, -6, -3, 1]
theorem hstep2 : plusV (-2) W2 = W3 := by decide +kernel
def W4 : List ℤ := [-35, -1, -1, 0, 0, 0, -3, -2, -3, -8, -9, -12, -21, -13, -5, -14, -18, -11, -11, -20, -1, -6, -14, -13, -8, -13, -21, -11, -8, -4, -4, -3, 1, 0, -2, -2, 1, 0, -2, -2, 1, 0, -2, 0, 1, 0, -2, -2, 1, 1, 0, -3, -5, -5, 0, 0, -5, -10, -12, -10, -8, -4, -9, -11, -14, -20, -25, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -2, -2, 0, 2, -1, -6, -3, -2, 0]
theorem hstep3 : plusV (0) W3 = W4 := by decide +kernel
def W5 : List ℤ := [-1, -1, -1, 4, 0, -3, 2, -3, 0, -1, -7, -1, -1, 11, -6, -10, 1, 21, 0, -8, -2, -6, -5, 4, 15, -5, -9, 4, 0, 5, -3, 1, 4, -2, -2, 1, 4, -2, -2, 1, 4, -2, -2, 1, 0, -2, -2, 1, 5, 0, -3, -5, -1, 4, 8, -1, -6, -8, 6, 8, 1, -5, -10, 2, 0, -5, 7, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -2, -2, 4, 2, 3, -6, -7, 6, 6, -2]
theorem hstep4 : plusV (4) W4 = W5 := by decide +kernel
def W6 : List ℤ := [25, -1, 3, 3, -3, 2, 0, 0, 5, -1, 6, 14, 20, 27, -4, 7, 30, 24, 7, 5, -3, 1, 10, 24, 16, 3, 14, 9, 8, 14, 1, 8, 1, -2, 1, 4, 1, -2, 1, 4, 1, -2, 2, 0, -2, -2, 1, 5, 3, -3, -5, -1, 7, 11, 5, -3, -5, 9, 20, 13, 5, -7, 1, 12, 10, 22, 22, 4, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1, -2, -2, 4, 5, 3, -3, -7, 3, 12, 1, -2]
theorem hstep5 : plusV (3) W5 = W6 := by decide +kernel
def W7 : List ℤ := [22, 3, 2, -4, 2, 0, -1, 5, -3, 4, 14, 15, 24, 6, 5, 28, 21, -1, 0, 11, 0, 8, 22, 13, -4, 10, 22, 5, 13, -3, 8, 4, -3, 1, 4, 1, -3, 1, 4, 1, -3, 2, 4, -2, -2, 1, 5, 3, -4, -5, -1, 7, 10, 4, -5, -6, 8, 19, 9, 1, -1, 0, 10, 6, 17, 17, 14, 2, 0, -1, -1, -1, 0, 0, 0, 0, 0, 1, 0, -1, -2, -2, 4, 5, 2, -3, -8, 3, 13, -1, -8, 1]
theorem hstep6 : plusV (-1) W6 = W7 := by decide +kernel
def W8 : List ℤ := [14, 2, -1, -1, 0, -1, 2, -3, -2, 8, 9, 9, -3, -17, 22, 15, -10, -24, -4, 22, 5, 16, 7, -13, -11, 10, 12, 4, -6, -5, 4, -7, -2, 4, 1, -3, -2, 4, 1, -3, -1, 4, -1, -2, 1, 5, 3, -4, -8, -1, 7, 10, 1, -8, -12, 5, 16, 6, -11, -13, 5, 7, 13, 5, 2, -1, 6, -3, -1, -1, -1, 3, 0, 0, 0, 0, 1, 0, -1, -2, -2, 4, 5, 2, -6, -8, 0, 13, 7, -14, -2, 4]
theorem hstep7 : plusV (-3) W7 = W8 := by decide +kernel
def W9 : List ℤ := [2, -1, 1, -2, -1, 2, -5, -2, 4, 5, 5, -13, -23, -1, 11, -14, -30, -20, 12, 20, 14, 3, -17, -17, -4, 4, 7, -12, -7, 3, -7, -3, 2, 1, -3, -2, 2, 1, -3, -1, 2, -1, -5, 1, 5, 3, -4, -8, -3, 7, 10, 1, -10, -14, 1, 14, 4, -13, -21, -3, 15, 11, 13, -6, -11, -4, -5, -2, -1, -1, 3, 2, 0, 0, 0, 1, 0, -1, -2, -2, 4, 5, 2, -6, -10, 0, 11, 7, -10, -6, 7, 1]
theorem hstep8 : plusV (-2) W8 = W9 := by decide +kernel
def W10 : List ℤ := [-6, 1, -3, -1, 2, -5, -2, 4, 5, 5, -11, -23, -1, 7, -14, -30, -20, 12, 20, -11, 3, -17, -17, -4, 4, 7, -18, -7, 3, -8, -3, 0, 1, -3, -2, 2, 1, -3, -1, 2, -1, -5, 0, 5, 3, -4, -8, -3, 7, 10, 1, -10, -14, 1, 14, 4, -13, -21, -3, 15, 8, 13, -11, -11, -4, -5, 4, 1, -1, 3, 2, -1, 0, 0, 1, 0, -1, -2, -2, 4, 5, 2, -6, -10, 0, 11, 7, -10, -13, 7, 14, -3]
theorem hstep9 : plusV (0) W9 = W10 := by decide +kernel
def W11 : List ℤ := [-24, -3, 0, 2, -5, -2, 4, 5, 5, -11, -22, -1, 7, -10, -30, -20, 12, 20, -11, -25, -17, -17, -4, 4, 7, -18, -37, 3, -8, 3, 0, 1, -3, -2, 2, 1, -3, -1, 2, -1, -5, 0, 7, 3, -4, -8, -3, 7, 10, 1, -10, -14, 1, 14, 4, -13, -21, -3, 15, 8, -14, -11, -19, -4, -5, 4, -14, -2, 3, 2, -1, 1, 0, 1, 0, -1, -2, -2, 4, 5, 2, -6, -10, 0, 11, 7, -10, -13, 4, 14, 1, -1]
theorem hstep10 : plusV (0) W10 = W11 := by decide +kernel
def W12 : List ℤ := [-48, 0, -1, -5, -2, 4, 5, 5, -11, -22, -4, 7, -10, -23, -20, 12, 20, -11, -25, -45, -17, -4, 4, 7, -18, -37, -18, -8, 3, -8, 1, -1, -2, 2, 1, -3, -1, 2, -1, -5, 0, 7, 2, -4, -8, -3, 7, 10, 1, -10, -14, 1, 14, 4, -13, -21, -3, 15, 8, -14, -34, -19, -15, -5, 4, -14, -49, -2, 2, -1, 1, -3, 1, 0, -1, -2, -2, 4, 5, 2, -6, -10, 0, 11, 7, -10, -13, 4, 14, 1, -21, 2]
theorem hstep11 : plusV (0) W11 = W12 := by decide +kernel
def W13 : List ℤ := [-14, -1, -5, 1, 4, 5, 8, -11, -16, 2, 8, 5, -14, -20, 18, 26, -2, -1, -30, -11, -1, 10, 13, -9, -16, -6, 5, 12, -5, -8, -1, -8, 5, 1, -3, -1, 5, -1, -5, 0, 10, 2, -9, -8, -3, 7, 10, 1, -7, -14, 1, 14, 7, -10, -15, 0, 18, 11, -2, -22, -13, -12, -1, 16, 1, -34, -13, 2, -1, 1, -3, 1, 0, 0, -2, -2, 4, 5, 2, -6, -10, 0, 11, 7, -7, -13, 7, 14, 2, -15, -8, -1]
theorem hstep12 : plusV (3) W12 = W13 := by decide +kernel
def W14 : List ℤ := [72, -5, 0, 10, 5, 8, -5, -16, 14, 20, 16, 16, -2, 38, 38, 10, 17, 18, 19, 63, 16, 25, 3, 2, 36, 29, 73, 13, -2, 35, -8, 4, 7, -3, -1, 5, 5, -5, 0, 10, 8, -9, -8, -3, 7, 10, 1, -7, -8, 1, 14, 7, -4, -9, 12, 24, 17, 4, 2, 11, 37, 5, 33, 25, -4, 17, 57, 9, 1, -3, 1, -1, 0, -2, -2, 4, 5, 2, -6, -10, 0, 11, 7, -7, -7, 7, 20, 2, -16, 4, 9, -5]
theorem hstep13 : plusV (6) W13 = W14 := by decide +kernel
def W15 : List ℤ := [102, 0, 5, 6, 8, -5, -15, 14, 22, 18, 24, 3, 41, 80, 12, 19, 21, 27, 68, 60, 26, 5, 4, 39, 36, 77, 65, 1, 36, 16, 4, 15, -2, -1, 5, 5, -4, 0, 10, 8, -8, -8, 7, 7, 10, 1, -7, -8, 2, 14, 7, -4, -8, 13, 26, 18, 5, 3, 15, 41, 56, 34, 23, 0, 22, 62, 82, 9, -3, 1, -1, -5, -2, -2, 4, 5, 2, -6, -10, 0, 11, 7, -7, -7, 8, 20, 3, -16, -4, 11, 8, 0]
theorem hstep14 : plusV (1) W14 = W15 := by decide +kernel
def W16 : List ℤ := [50, 5, 6, 1, -5, -15, 7, 22, 4, 10, -6, 6, 59, 6, 5, 7, 6, 12, 25, 31, -2, -10, 25, 15, 28, 37, -15, 15, 9, -3, 15, 8, -8, 5, 5, -4, -7, 10, 8, -8, -15, 7, 15, 10, 1, -7, -8, 2, 7, 7, -4, -8, 6, 19, 4, -2, -4, 8, 13, 28, 11, 16, -7, -6, 27, 47, 43, -11, 1, -1, -5, -2, -2, 2, 5, 2, -6, -10, 0, 11, 7, -7, -7, 8, 13, 3, -23, -4, 15, -6, 10, 10]
theorem hstep15 : plusV (-7) W15 = W16 := by decide +kernel
def W17 : List ℤ := [-103, 6, 6, -18, -15, 7, 9, 4, -16, -32, -15, -6, -33, -45, -19, -20, -27, -79, -34, -54, -23, -1, -11, -11, -54, -67, -62, -30, -16, -32, 8, -2, -8, 5, -4, -7, -3, 8, -8, -15, -6, 15, 2, 1, -7, -8, 2, 7, -6, -4, -8, 6, 6, -9, -28, -17, -5, 0, -24, -41, -65, -20, -15, -25, -18, -22, -80, -14, -1, -5, -2, 3, 2, 3, 2, -6, -10, 0, 11, 7, -7, -7, 8, 13, -10, -23, -17, 15, 9, -16, -15, 8]
theorem hstep16 : plusV (-13) W16 = W17 := by decide +kernel
def W18 : List ℤ := [-138, 6, -12, -16, 7, 9, 3, -16, -34, -17, -15, -38, -48, -79, -22, -29, -82, -42, -59, -77, -2, -13, -13, -57, -74, -66, -85, -19, -33, -48, -2, -24, 4, -4, -7, -3, 7, -8, -15, -6, 14, 2, -14, -7, -8, 2, 7, -6, -5, -8, 6, 6, -10, -29, -19, -6, -1, -25, -45, -69, -45, -16, -12, -22, -27, -85, -109, -7, -5, -2, 3, 8, 3, 4, -6, -10, 0, 11, 7, -7, -7, 8, 13, -10, -24, -17, 14, 9, -8, -17, -9, -8]
theorem hstep17 : plusV (-1) W17 = W18 := by decide +kernel
def W19 : List ℤ := [-60, -12, -10, 15, 9, 3, -8, -34, -1, 1, -26, -8, -55, -48, -13, -66, -18, 5, -37, -30, -5, 3, -41, -50, -10, -53, -25, -9, -40, 11, -24, -18, 4, -7, -3, 7, 0, -15, -6, 14, 10, -14, -13, -8, 2, 7, -6, -5, 0, 6, 6, -10, -21, -11, 10, 7, -17, -37, -37, -13, -2, -4, -9, 5, -45, -69, -45, 9, -2, 3, 8, 9, 4, -3, -10, 0, 11, 7, -7, -7, 8, 13, -10, -24, -9, 14, 17, -8, -19, 7, 15, -15]
theorem hstep18 : plusV (8) W18 = W19 := by decide +kernel
def W20 : List ℤ := [-3, -10, 3, 18, 3, -8, -25, -1, 19, -8, 5, -10, -21, 31, -48, 0, 32, 35, 15, -26, 12, -23, -32, 17, 10, 11, 6, -13, 20, 17, -18, 9, 2, -3, 7, 0, -6, -6, 14, 10, -5, -13, 6, 2, 7, -6, -5, 0, 15, 6, -10, -21, -2, 19, 25, -8, -28, -28, 23, 34, 38, 0, -19, -9, -24, 0, 4, 8, 3, 8, 9, -8, -3, -6, 0, 11, 7, -7, -7, 8, 13, -10, -24, -9, 23, 17, 1, -19, -17, 33, -10, -6]
theorem hstep19 : plusV (9) W19 = W20 := by decide +kernel
def W21 : List ℤ := [64, 3, 8, 11, -8, -25, 7, 19, 8, 21, 0, 19, 55, 10, 16, 48, 59, 79, 14, 2, -15, -16, 33, 34, 67, 38, 13, 44, 25, 17, 9, 20, 5, 7, 0, -6, 2, 14, 10, -5, -5, 6, 12, 7, -6, -5, 0, 15, 14, -10, -21, -2, 27, 33, 8, -20, -20, 31, 66, 70, 4, -11, -30, 8, 40, 44, 51, -2, 8, 9, -8, -13, -6, -3, 11, 7, -7, -7, 8, 13, -10, -24, -9, 23, 25, 1, -11, -17, 15, 6, 9, 14]
theorem hstep20 : plusV (8) W20 = W21 := by decide +kernel
def W22 : List ℤ := [16, 8, 14, -13, -25, 7, 14, 8, 11, -10, 19, 30, -5, 53, 38, 49, 64, -26, -23, 18, -21, 23, 24, 52, 3, -7, 46, 10, 12, 12, 20, 27, 2, 0, -6, 2, 9, 10, -5, -5, 1, 12, 2, -6, -5, 0, 15, 14, -15, -21, -2, 27, 28, 3, -30, -25, 26, 61, 50, -16, -49, -35, 12, 20, 19, 26, 36, 3, 9, -8, -13, -3, -3, 5, 7, -7, -7, 8, 13, -10, -24, -9, 23, 25, -4, -11, -22, 15, 15, -1, -14, 10]
theorem hstep21 : plusV (-5) W21 = W22 := by decide +kernel
def W23 : List ℤ := [115, 14, -5, -22, 7, 14, 11, 11, -4, 25, 35, 10, 62, 59, 55, 70, -17, 1, 33, 113, 26, 30, 58, 12, 14, 58, 97, 21, 15, 13, 27, -4, 3, -6, 2, 9, 13, -5, -5, 1, 15, 2, -11, -5, 0, 15, 14, -15, -18, -2, 27, 28, 6, -27, -19, 29, 64, 53, -4, -37, 34, 15, 67, 31, 41, 51, 105, 10, -8, -13, -3, 5, 5, 4, -7, -7, 8, 13, -10, -24, -9, 23, 25, -4, -8, -22, 18, 15, 19, -8, 0, -5]
theorem hstep22 : plusV (3) W22 = W23 := by decide +kernel
def W24 : List ℤ := [189, -5, -8, 3, 14, 11, 7, -4, 17, 27, 9, 42, 47, 45, 62, -25, -11, 1, 93, 153, 26, 50, 4, 2, 30, 81, 99, 3, 9, 39, -4, -26, -10, 2, 9, 13, -9, -5, 1, 15, -2, -11, -4, 0, 15, 14, -15, -18, -6, 27, 28, 6, -31, -23, 21, 60, 49, -8, -53, 18, 67, 63, 73, 25, 31, 85, 76, 7, -13, -3, 5, 19, 4, -2, -7, 8, 13, -10, -24, -9, 23, 25, -4, -8, -26, 18, 11, 19, 19, -8, 32, -5]
theorem hstep23 : plusV (-4) W23 = W24 := by decide +kernel
def W25 : List ℤ := [9, -8, -2, -2, 11, 7, -20, 17, -5, -23, 16, -33, -3, -4, -57, -43, -47, -35, 73, -27, 34, -28, -30, -18, -31, 35, -63, -39, 23, -34, -26, -14, -14, 9, 13, -9, -21, 1, 15, -2, -27, -4, 15, 15, 14, -15, -18, -6, 11, 28, 6, -31, -39, 5, 28, 33, -24, -69, -46, 3, 56, 57, -5, -33, 5, -4, -42, -15, -3, 5, 19, -1, -2, -3, 8, 13, -10, -24, -9, 23, 25, -4, -8, -26, 2, 11, 3, 19, -12, 0, -12, 1]
theorem hstep24 : plusV (-16) W24 = W25 := by decide +kernel
def W26 : List ℤ := [-129, -2, -10, 6, 7, -20, 12, -5, -33, 6, -52, -28, -19, -118, -53, -57, -50, 33, -52, -128, -33, -40, -28, -46, 0, -83, -140, 8, -39, -38, -14, -8, 4, 13, -9, -21, -4, 15, -2, -27, -9, 15, 13, 14, -15, -18, -6, 11, 23, 6, -31, -39, 0, 23, 23, -29, -74, -51, -17, 36, -18, -10, -85, -15, -29, -67, -106, -30, 5, 19, -1, -10, -3, 6, 13, -10, -24, -9, 23, 25, -4, -8, -26, 2, 6, 3, 14, -12, -26, -22, 15, 15]
theorem hstep25 : plusV (-5) W25 = W26 := by decide +kernel
def W27 : List ℤ := [-272, -10, 4, 6, -20, 12, -6, -33, 4, -54, -25, -24, -121, -59, -59, -52, 30, -60, -133, -178, -41, -30, -48, -3, -90, -144, -92, -42, -39, -22, -8, 23, 12, -9, -21, -4, 14, -2, -27, -9, 14, 13, -13, -15, -18, -6, 11, 23, 5, -31, -39, 0, 22, 22, -31, -75, -52, -18, 32, -22, -130, -86, -56, -33, -72, -111, -174, -4, 19, -1, -10, -5, 6, 10, -10, -24, -9, 23, 25, -4, -8, -26, 2, 6, 2, 14, -13, -26, -36, 13, -25, -2]
theorem hstep26 : plusV (-1) W26 = W27 := by decide +kernel
def W28 : List ℤ := [-118, 4, -4, -2, 12, -6, -15, 4, -18, 11, 6, -31, -5, -41, -16, 66, -6, 11, -88, -63, -12, -12, 33, -36, -18, -20, -7, 15, -4, -28, 23, 8, 9, -21, -4, 14, 16, -27, -9, 14, 31, -13, -24, -18, -6, 11, 23, 5, -13, -39, 0, 22, 40, -13, -39, -34, 0, 50, 50, -58, -61, -38, -20, 0, -21, -84, 27, 33, -1, -10, -5, -4, 10, -4, -24, -9, 23, 25, -4, -8, -26, 2, 6, 2, 32, -13, -8, -36, 5, 11, -11, -27]
theorem hstep27 : plusV (18) W27 = W28 := by decide +kernel
def W29 : List ℤ := [153, -4, 2, 26, -6, -15, 18, -18, 39, 34, -8, 65, 1, 50, 94, 22, 53, 24, 7, 163, 2, 61, -8, 24, 78, 49, 136, 38, -14, 84, 8, -17, -7, -4, 14, 16, -13, -9, 14, 31, 1, -24, -4, -6, 11, 23, 5, -13, -25, 0, 22, 40, 1, -25, -6, 14, 64, 64, -2, -5, 40, -6, 55, 35, -14, 97, 139, 30, -10, -5, -4, 14, -4, -14, -9, 23, 25, -4, -8, -26, 2, 6, 2, 32, 1, -8, -22, 5, 34, 17, 3, -9]
theorem hstep28 : plusV (14) W28 = W29 := by decide +kernel
def W30 : List ℤ := [224, 2, 22, -8, -15, 18, -20, 39, 30, -12, 56, -9, 44, 160, 18, 49, 18, -9, 153, 159, 59, -12, 20, 72, 35, 128, 117, -20, 82, 28, -17, 10, -6, 14, 16, -13, -11, 14, 31, 1, -26, -4, 25, 11, 23, 5, -13, -25, -2, 22, 40, 1, -27, -8, 10, 62, 62, -4, -13, 32, 103, 53, 73, -22, 87, 129, 81, -9, -5, -4, 14, -8, -14, -13, 23, 25, -4, -8, -26, 2, 6, 2, 32, 1, -10, -22, 3, 34, 25, -1, -19, 14]
theorem hstep29 : plusV (-2) W29 = W30 := by decide +kernel
def W31 : List ℤ := [108, 22, -6, -26, 18, -20, 28, 30, -34, 34, -26, -11, 127, -13, 27, -4, -42, 65, 104, -25, -23, -2, 50, 2, 51, 73, -58, 49, 17, -50, 10, 9, 3, 16, -13, -11, 3, 31, 1, -26, -15, 25, 12, 23, 5, -13, -25, -2, 11, 40, 1, -27, -19, -1, 40, 51, -15, -24, -12, 59, 52, 62, -49, 43, 74, 26, 40, -31, -4, 14, -8, -12, -13, 9, 25, -4, -8, -26, 2, 6, 2, 32, 1, -10, -33, 3, 23, 25, -18, -41, 39, 31]
theorem hstep30 : plusV (-11) W30 = W31 := by decide +kernel
def W32 : List ℤ := [-206, -6, -4, -2, -20, 28, 10, -34, -6, -66, -28, 27, -73, -42, -44, -82, 5, -56, -125, -108, -22, 10, -38, -9, -67, -138, -79, -43, -70, 1, 9, 2, -4, -13, -11, 3, 11, 1, -26, -15, 5, 12, -3, 5, -13, -25, -2, 11, 20, 1, -27, -19, -21, 20, 11, -35, -44, -32, -21, -28, -78, -69, 9, -6, -74, -60, -135, -19, 14, -8, -12, 9, 9, 12, -4, -8, -26, 2, 6, 2, 32, 1, -10, -33, -17, 23, 5, -18, -31, -1, -23, 1]
theorem hstep31 : plusV (-20) W31 = W32 := by decide +kernel
def W33 : List ℤ := [-107, -4, -8, -8, 28, 10, -22, -6, -42, -4, 35, -13, -6, -39, -58, 29, -20, -29, -48, -33, 22, -14, 15, -31, -54, -31, -17, -34, 13, -31, 2, -10, -1, -11, 3, 11, 13, -26, -15, 5, 24, -3, -10, -13, -25, -2, 11, 20, 13, -27, -19, -21, 32, 23, -11, -32, -20, -9, 20, -30, -38, 21, 13, -26, 0, -75, -60, 19, -8, -12, 9, 3, 12, 5, -8, -26, 2, 6, 2, 32, 1, -10, -33, -17, 35, 5, -6, -31, 8, 1, 6, -26]
theorem hstep32 : plusV (12) W32 = W33 := by decide +kernel
def W34 : List ℤ := [-14, -8, -12, 33, 10, -22, -1, -42, 6, 45, -9, 19, -24, -82, 39, -10, -14, -8, -8, 7, -9, 25, -21, -39, 4, 3, -25, 28, -26, 19, -10, -17, -6, 3, 11, 13, -21, -15, 5, 24, 2, -10, -8, -25, -2, 11, 20, 13, -22, -19, -21, 32, 28, -6, -22, -15, -4, 25, -10, -18, 0, 18, -48, 20, -50, -35, 30, 16, -12, 9, 3, 8, 5, 4, -26, 2, 6, 2, 32, 1, -10, -33, -17, 35, 10, -6, -26, 8, 3, 16, 14, -15]
theorem hstep33 : plusV (5) W33 = W34 := by decide +kernel
def W35 : List ℤ := [13, -12, 25, 10, -22, -1, -42, 6, 45, -9, 13, -24, -82, 43, -10, -14, -8, -8, 7, 57, 25, -21, -39, 4, 3, -25, 52, -26, 19, 36, -17, 1, 3, 11, 13, -21, -15, 5, 24, 2, -10, -8, -1, -2, 11, 20, 13, -22, -19, -21, 32, 28, -6, -22, -15, -4, 25, -10, -18, 0, 15, -48, 17, -50, -35, 30, -1, -10, 9, 3, 8, -3, 4, -21, 2, 6, 2, 32, 1, -10, -33, -17, 35, 10, -6, -26, 8, 3, 6, 14, -27, 5]
theorem hstep34 : plusV (0) W34 = W35 := by decide +kernel
def W36 : List ℤ := [109, 25, -2, -14, -1, -42, 14, 45, 7, 29, -13, -42, 67, 41, 2, 8, 16, 71, 97, -12, -13, -23, 20, 27, 31, 84, -4, 43, 44, -43, 1, 15, 19, 13, -21, -15, 13, 24, 2, -10, 0, -1, 0, 11, 20, 13, -22, -19, -13, 32, 28, -6, -14, -7, 12, 33, -2, -10, 32, 47, 25, 25, -25, -3, 70, 39, 22, -1, 3, 8, -3, -8, -21, 6, 6, 2, 32, 1, -10, -33, -17, 35, 10, -6, -18, 8, 11, 6, -3, -11, 38, 24]
theorem hstep35 : plusV (8) W35 = W36 := by decide +kernel
def W37 : List ℤ := [-49, -2, 11, -11, -42, 14, 35, 7, 9, -33, -33, 17, 11, -27, -12, -4, 41, 17, -62, -85, -33, 0, 7, 1, 14, -44, -40, 14, -53, 9, 15, 11, 3, -21, -15, 13, 14, 2, -10, 0, -11, 0, 1, 20, 13, -22, -19, -13, 22, 28, -6, -14, -17, 2, 13, -12, -20, 22, 7, -15, -30, -35, -17, 30, -11, -28, -3, 3, 8, -3, -8, 4, 6, -15, 2, 32, 1, -10, -33, -17, 35, 10, -6, -18, -2, 11, -4, -3, -10, 18, -5, 2]
theorem hstep36 : plusV (-10) W36 = W37 := by decide +kernel
def W38 : List ℤ := [76, 11, -13, -33, 14, 35, 16, 9, -15, -15, 29, 56, 0, 56, 14, 59, 44, 10, -40, 95, 9, 25, 19, 41, 19, -4, 95, -26, 18, 48, 11, -6, -12, -15, 13, 14, 11, -10, 0, -11, 9, 1, 20, 13, -22, -19, -13, 22, 37, -6, -14, -17, 11, 22, 6, -11, 31, 16, 21, 6, 18, -8, 69, 25, 17, 42, 46, -3, -3, -8, 4, 4, -15, 8, 32, 1, -10, -33, -17, 35, 10, -6, -18, -2, 20, -4, 6, -10, 33, 13, -9, -10]
theorem hstep37 : plusV (9) W37 = W38 := by decide +kernel
def W39 : List ℤ := [149, -13, -22, 18, 35, 16, 13, -15, -7, 37, 48, 20, 68, 57, 67, 52, 22, -8, 115, 73, 29, 27, 49, 31, 24, 111, 45, 30, 52, 1, -6, -13, -11, 13, 14, 11, -6, 0, -11, 9, 5, 20, 2, -22, -19, -13, 22, 37, -2, -14, -17, 11, 26, 10, -3, 35, 20, 25, 22, 34, 33, 73, 40, 33, 62, 66, 52, 6, -8, 4, 4, -4, 8, 17, 1, -10, -33, -17, 35, 10, -6, -18, -2, 20, 0, 6, -6, 33, 24, -1, 3, 0]
theorem hstep38 : plusV (4) W38 = W39 := by decide +kernel
def W40 : List ℤ := [-7, -22, 5, 19, 16, 13, -31, -7, 5, 16, -7, -12, 9, -5, 20, -10, -56, -13, -7, 24, 11, 17, -1, -24, -1, -19, 13, 4, -15, 1, -13, 8, -3, 14, 11, -6, -16, -11, 9, 5, 4, 2, -13, -19, -13, 22, 37, -2, -30, -17, 11, 26, -6, -19, 3, 4, 9, 6, -30, -31, 0, 24, -16, -2, -14, -28, 20, -3, 4, 4, -4, -5, 17, 9, -10, -33, -17, 35, 10, -6, -18, -2, 20, 0, -10, -6, 17, 24, -7, -29, -8, -11]
theorem hstep39 : plusV (-16) W39 = W40 := by decide +kernel
def W41 : List ℤ := [-42, 5, -3, 13, 13, -31, -10, 5, 10, -13, -18, -6, -14, 1, -16, -62, -22, -31, 9, 9, 14, -7, -30, -10, -40, 1, 5, -24, -2, -3, 8, 6, 11, 11, -6, -16, -14, 9, 5, 4, -1, -13, -14, -13, 22, 37, -2, -30, -20, 11, 26, -6, -22, 0, -2, 6, 3, -33, -43, -12, 25, -19, -14, -26, -43, 5, -30, 8, 4, -4, -5, -5, 9, 7, -33, -17, 35, 10, -6, -18, -2, 20, 0, -10, -9, 17, 21, -7, -42, -14, -11, 9]
theorem hstep40 : plusV (-3) W40 = W41 := by decide +kernel
def W42 : List ℤ := [-87, -3, 18, 9, -31, -10, 1, 10, -21, -26, 1, -34, -11, -80, -70, -30, -43, -23, -11, -97, -11, -38, -18, -52, -27, -11, -89, -14, -7, -59, 6, -9, 7, -6, -16, -14, 5, 5, 4, -1, -17, -14, -9, 22, 37, -2, -30, -20, 7, 26, -6, -22, -4, -6, -2, -1, -37, -47, -28, 9, -11, -18, -45, -59, -15, -50, -50, 3, -4, -5, -5, 14, 7, -24, -17, 35, 10, -6, -18, -2, 20, 0, -10, -9, 13, 21, -11, -42, -6, -19, 29, 5]
theorem hstep41 : plusV (-4) W41 = W42 := by decide +kernel
def W43 : List ℤ := [-149, 18, 6, -32, -10, 1, 9, -21, -28, -1, -28, -16, -83, -103, -32, -45, -26, -19, -102, -140, -39, -20, -54, -30, -18, -93, -141, -10, -60, -32, -9, -1, -7, -16, -14, 5, 4, 4, -1, -17, -15, -9, 21, 37, -2, -30, -20, 7, 25, -6, -22, -4, -7, -3, -3, -38, -48, -29, 5, -15, -70, -46, -55, -19, -55, -55, -57, -21, -5, -5, 14, 4, -24, -10, 35, 10, -6, -18, -2, 20, 0, -10, -9, 13, 20, -11, -43, -6, -13, 27, -4, 4]
theorem hstep42 : plusV (-1) W42 = W43 := by decide +kernel
def W44 : List ℤ := [-93, 6, -14, 2, 1, 9, -9, -28, 23, -4, -11, -23, -67, 22, -21, -2, 17, -6, -80, -47, -8, -30, -6, 18, -9, -93, -30, -24, -20, 7, -1, -4, -4, -14, 5, 4, 16, -1, -17, -15, 3, 21, 20, -2, -30, -20, 7, 25, 6, -22, -4, -7, 9, 9, -14, -36, -17, 17, 33, -22, -54, -43, 29, -7, 5, 3, -60, -20, -5, 14, 4, -6, -10, 11, 10, -6, -18, -2, 20, 0, -10, -9, 13, 20, 1, -43, 6, -13, 18, 20, -17, -1]
theorem hstep43 : plusV (12) W43 = W44 := by decide +kernel
def W45 : List ℤ := [52, -14, 8, 13, 9, -9, -16, 23, 20, 13, -15, -7, 58, 42, 22, 41, 30, 16, 13, 32, -18, 18, 42, 27, -9, 18, 45, 16, 19, 4, -4, 8, -2, 5, 4, 16, 11, -17, -15, 3, 33, 20, -17, -30, -20, 7, 25, 6, -10, -4, -7, 9, 21, -2, -12, -5, 29, 45, 26, -6, -17, 41, 7, 53, 63, 0, -4, -2, 14, 4, -6, -4, 11, 0, -6, -18, -2, 20, 0, -10, -9, 13, 20, 1, -31, 6, -1, 18, 19, 7, 11, -17]
theorem hstep44 : plusV (12) W44 = W45 := by decide +kernel
def W46 : List ℤ := [10, 8, -1, 4, -9, -16, 18, 20, 3, -25, -14, 33, 27, -17, 31, 20, 1, -27, 7, 73, 13, 32, 17, -24, -17, 25, 80, 4, -1, 23, 8, 5, 0, 4, 16, 11, -22, -15, 3, 33, 15, -17, -27, -20, 7, 25, 6, -10, -9, -7, 9, 21, -7, -17, -15, 24, 40, 21, -26, -37, 20, 2, 18, 43, -25, -29, 35, 47, 4, -6, -4, -3, 0, 5, -18, -2, 20, 0, -10, -9, 13, 20, 1, -31, 1, -1, 13, 19, 3, 1, -48, -15]
theorem hstep45 : plusV (-5) W45 = W46 := by decide +kernel
def W47 : List ℤ := [158, -1, 12, -4, -16, 18, 25, 3, -15, -4, 38, 52, -2, 44, 30, 11, -12, 47, 98, 167, 37, 27, -14, -2, 60, 100, 115, 14, 28, 44, 5, -14, 9, 16, 11, -22, -10, 3, 33, 15, -12, -27, 13, 7, 25, 6, -10, -9, -2, 9, 21, -7, -12, -10, 34, 45, 26, -21, -17, 40, 117, 23, 62, -5, -4, 60, 115, 19, -6, -4, -3, 8, 5, -18, -2, 20, 0, -10, -9, 13, 20, 1, -31, 1, 4, 13, 24, 3, 9, -38, 16, 3]
theorem hstep46 : plusV (5) W46 = W47 := by decide +kernel
def W48 : List ℤ := [133, 12, -5, -21, 18, 25, -2, -15, -14, 28, 56, -27, 29, 60, 1, -22, 32, 58, 142, 11, 22, -24, -12, 45, 65, 95, -11, 13, 39, 12, -14, 3, 11, 11, -22, -10, -2, 33, 15, -12, -32, 13, 22, 25, 6, -10, -9, -2, 4, 21, -7, -12, -15, 29, 35, 21, -26, -22, 20, 97, 59, 57, -10, -24, 35, 90, 49, -18, -4, -3, 8, 4, -18, 3, 20, 0, -10, -9, 13, 20, 1, -31, 1, 4, 8, 24, -2, 9, -33, 6, 34, 33]
theorem hstep47 : plusV (-5) W47 = W48 := by decide +kernel
def W49 : List ℤ := [-81, -5, -9, 4, 25, -2, -29, -14, 0, 28, -30, -41, 18, -18, -50, 4, 16, 30, -59, -117, -38, -40, 17, 23, -3, -67, -99, -3, -2, -28, 3, 10, -3, -22, -10, -2, 19, 15, -12, -32, -1, 22, 13, 6, -10, -9, -2, 4, 7, -7, -12, -15, 15, 21, -7, -40, -36, 6, 41, 3, -64, -24, -53, -21, 20, -21, -68, -36, -3, 8, 4, -6, 3, 2, 0, -10, -9, 13, 20, 1, -31, 1, 4, 8, 10, -2, -5, -33, -8, 6, 21, 15]
theorem hstep48 : plusV (-14) W48 = W49 := by decide +kernel
def W50 : List ℤ := [-131, -9, -1, 26, -2, -29, -13, 0, 30, -28, -43, 23, -15, -47, 6, 18, 33, -51, -112, -105, -39, 19, 25, 0, -60, -95, -53, 1, -27, -18, 10, 1, -21, -10, -2, 19, 16, -12, -32, -1, 23, 13, -26, -10, -9, -2, 4, 7, -6, -12, -15, 15, 22, -6, -38, -35, 7, 42, 7, -60, -104, -52, -25, 24, -16, -63, -82, -4, 8, 4, -6, -2, 2, 3, -10, -9, 13, 20, 1, -31, 1, 4, 8, 10, -1, -5, -32, -8, 9, 23, -23, -12]
theorem hstep49 : plusV (1) W49 = W50 := by decide +kernel
def W51 : List ℤ := [-9, -1, 17, 7, -29, -13, 9, 30, -10, -25, 11, 30, -20, 0, 36, 51, -24, -40, -60, 88, 28, 43, 18, -33, -32, -17, 90, 0, -9, 13, 1, -5, -1, -2, 19, 16, -3, -32, -1, 23, 22, -26, -11, -9, -2, 4, 7, -6, -3, -15, 15, 22, 3, -29, -17, 16, 51, 16, -24, -68, 5, -16, 57, 20, -18, -37, 37, 31, 4, -6, -2, -7, 3, -8, -9, 13, 20, 1, -31, 1, 4, 8, 10, -1, 4, -32, 1, 9, 33, -5, -40, -32]
theorem hstep50 : plusV (9) W50 = W51 := by decide +kernel
def W52 : List ℤ := [191, 17, 6, -19, -13, 9, 40, -10, -5, 31, 39, 30, 30, 64, 71, -4, -10, 20, 138, 170, 53, 38, -13, -2, 53, 130, 128, 21, 23, 45, -5, -3, 8, 19, 16, -3, -22, -1, 23, 22, -16, -11, 14, -2, 4, 7, -6, -3, -5, 15, 22, 3, -19, -7, 36, 61, 26, -14, -28, 45, 120, 67, 54, 22, 13, 87, 131, 26, -6, -2, -7, 2, -8, -6, 13, 20, 1, -31, 1, 4, 8, 10, -1, 4, -22, 1, 19, 33, -4, -20, 18, -1]
theorem hstep51 : plusV (10) W51 = W52 := by decide +kernel
def W53 : List ℤ := [87, 6, -2, -26, 9, 40, -23, -5, 5, 13, 25, -35, 25, 46, -30, -36, -19, 34, 105, 34, 25, -39, -28, 14, 39, 76, -2, -16, 32, 5, -3, 2, 6, 16, -3, -22, -14, 23, 22, -16, -24, 14, 20, 4, 7, -6, -3, -5, 2, 22, 3, -19, -20, 23, 35, 13, -27, -41, -7, 68, 79, 41, -8, -39, 22, 66, 29, -22, -2, -7, 2, 9, -6, 5, 20, 1, -31, 1, 4, 8, 10, -1, 4, -22, -12, 19, 20, -4, -25, -8, 35, 23]
theorem hstep52 : plusV (-13) W52 = W53 := by decide +kernel
def W54 : List ℤ := [-117, -2, -20, -4, 40, -23, -18, 5, -13, -1, -42, -40, 7, -69, -62, -45, -5, 1, -31, -163, -52, -54, -12, 0, -15, -54, -151, -7, -8, -56, 2, 0, 3, -3, -22, -14, 10, 22, -16, -24, 1, 20, -12, 7, -6, -3, -5, 2, 9, 3, -19, -20, 10, 22, -13, -40, -54, -20, 16, 27, -74, -21, -83, -30, 1, -36, -114, -26, -7, 2, 9, 0, 5, 14, 1, -31, 1, 4, 8, 10, -1, 4, -22, -12, 6, 20, -17, -25, -11, 9, 22, 22]
theorem hstep53 : plusV (-13) W53 = W54 := by decide +kernel
def W55 : List ℤ := [-247, -20, -6, 37, -23, -18, 2, -13, -7, -48, -40, -8, -78, -95, -51, -11, -8, -55, -178, -187, -57, -18, -6, -24, -75, -163, -134, -17, -59, -44, 0, 0, -6, -22, -14, 10, 19, -16, -24, 1, 17, -12, -17, -6, -3, -5, 2, 9, 0, -19, -20, 10, 19, -16, -46, -57, -23, 13, 15, -86, -143, -86, -47, -11, -51, -129, -142, -6, 2, 9, 0, 3, 14, 6, -31, 1, 4, 8, 10, -1, 4, -22, -12, 6, 17, -17, -28, -11, 11, 16, -33, -16]
theorem hstep54 : plusV (-3) W54 = W55 := by decide +kernel
def W56 : List ℤ := [-10, -6, 17, -1, -18, 2, 9, -7, -4, 4, 8, 32, -29, 6, 33, 36, 11, -2, -77, 42, 4, 38, 20, -9, -9, -46, 62, 7, -22, 29, 0, 0, 0, -14, 10, 19, 6, -24, 1, 17, 10, -17, -5, -3, -5, 2, 9, 0, 3, -20, 10, 19, 6, -24, -13, -1, 35, 37, 2, -55, -22, -25, 37, 37, -19, -32, 32, 19, 9, 0, 3, -6, 6, -17, 1, 4, 8, 10, -1, 4, -22, -12, 6, 17, 5, -28, 11, 11, 16, 11, -35, -24]
theorem hstep55 : plusV (22) W55 = W56 := by decide +kernel
def W57 : List ℤ := [230, 17, -7, -4, 2, 9, 7, -4, 32, 36, 46, 41, 48, 108, 64, 39, 40, 35, 112, 207, 52, 48, 19, 33, 52, 118, 178, 20, 43, 66, 0, 0, 0, 10, 19, 6, -10, 1, 17, 10, -3, -5, 14, -5, 2, 9, 0, 3, -6, 10, 19, 6, -10, 1, 27, 49, 51, 16, 1, 34, 112, 51, 81, 37, 38, 102, 136, 19, 0, 3, -6, 0, -17, 7, 4, 8, 10, -1, 4, -22, -12, 6, 17, 5, -14, 11, 25, 16, 11, -7, 8, 1]
theorem hstep56 : plusV (14) W56 = W57 := by decide +kernel
def W58 : List ℤ := [178, -7, 13, -8, 9, 7, -14, 32, 16, 26, 31, -2, 78, 56, 19, 20, 5, 32, 157, 87, 38, -1, 13, 22, 48, 138, 65, 13, 56, 11, 0, 0, 0, 19, 6, -10, -9, 17, 10, -3, -15, 14, 5, 2, 9, 0, 3, -6, 0, 19, 6, -10, -9, 17, 29, 41, 6, -9, -6, 72, 97, 71, 18, -2, 52, 86, 86, -3, 3, -6, 0, 0, 7, -13, 8, 10, -1, 4, -22, -12, 6, 17, 5, -14, 1, 25, 6, 11, -7, -12, 33, 17]
theorem hstep57 : plusV (-10) W57 = W58 := by decide +kernel
def W59 : List ℤ := [-43, 13, -15, -10, 7, -14, 13, 16, -12, -7, -21, -17, -1, -47, -18, -33, -25, 5, -8, -62, -20, -25, -16, -9, 5, -11, -71, -1, -8, -30, 0, 0, 0, 6, -10, -9, -2, 10, -3, -15, -5, 5, -1, 9, 0, 3, -6, 0, 0, 6, -10, -9, -2, 10, 3, -13, -28, -25, -4, 21, -18, -1, -48, -24, -9, -9, -40, -12, -6, 0, 0, 0, -13, 15, 10, -1, 4, -22, -12, 6, 17, 5, -14, 1, 6, 6, -8, -7, -12, -5, 17, 10]
theorem hstep58 : plusV (-19) W58 = W59 := by decide +kernel
def W60 : List ℤ := [-181, -15, 3, 1, -14, 13, 10, -12, -19, -33, -23, -31, -65, -49, -45, -37, -13, -56, -92, -139, -31, -28, -21, -13, -53, -95, -112, -26, -36, -38, 0, 0, 0, -10, -9, -2, 4, -3, -15, -5, -1, -1, -6, 0, 3, -6, 0, 0, 0, -10, -9, -2, 4, -3, -25, -34, -31, -10, -3, -42, -84, -54, -36, -33, -39, -70, -109, -11, 0, 0, 0, 0, 15, -3, -1, 4, -22, -12, 6, 17, 5, -14, 1, 6, 0, -8, -13, -12, -5, 5, -22, -3]
theorem hstep59 : plusV (-6) W59 = W60 := by decide +kernel
def W61 : List ℤ := [-97, 3, -14, -4, 13, 10, -2, -19, -13, -3, -21, -15, -19, -38, -17, 7, -26, -12, -89, -55, -18, -1, 7, -23, -25, -72, -40, -6, -28, -20, 0, 0, 0, -9, -2, 4, 7, -15, -5, -1, 9, -6, -5, 3, -6, 0, 0, 0, 0, -9, -2, 4, 7, -15, -14, -21, 0, 7, -2, -44, -54, -26, -15, 1, -20, -59, -37, -1, 0, 0, 0, 0, -3, 14, 4, -22, -12, 6, 17, 5, -14, 1, 6, 0, 2, -13, -2, -5, 5, -2, -14, -15]
theorem hstep60 : plusV (10) W60 = W61 := by decide +kernel
def W62 : List ℤ := [8, -14, -1, 22, 10, -2, -10, -13, 15, -3, -6, 26, -11, 12, 25, -8, 15, -17, -10, 42, 8, 25, -5, 2, -9, -4, 38, -1, -11, 22, 0, 0, 0, -2, 4, 7, -6, -5, -1, 9, 3, -5, 2, -6, 0, 0, 0, 0, 0, -2, 4, 7, -6, -5, -3, 9, 16, 7, -8, -18, 7, -6, 26, 16, -14, 8, 13, 9, 0, 0, 0, 0, 14, 1, -22, -12, 6, 17, 5, -14, 1, 6, 0, 2, -4, -2, 4, 5, -2, 4, -15, -5]
theorem hstep61 : plusV (9) W61 = W62 := by decide +kernel
def W63 : List ℤ := [58, -1, 8, 12, -2, -10, -11, 15, 1, -2, 28, -1, 18, 28, -4, 19, -11, 6, 52, 51, 27, -1, 6, -3, 10, 46, 42, -5, 24, 5, 0, 0, 0, 4, 7, -6, -3, -1, 9, 3, -3, 2, 3, 0, 0, 0, 0, 0, 0, 4, 7, -6, -3, -1, 13, 18, 9, -6, -10, 15, 43, 28, 21, -6, 18, 23, 38, 3, 0, 0, 0, 0, 1, -8, -12, 6, 17, 5, -14, 1, 6, 0, 2, -4, 0, 4, 7, -2, 4, -11, 7, -1]
theorem hstep62 : plusV (2) W62 = W63 := by decide +kernel
def W64 : List ℤ := [30, 8, 11, -6, -10, -11, 11, 1, -10, 20, -5, -2, 16, -18, 11, -19, -6, 20, 31, 8, -5, -2, -11, -2, 18, 26, -14, 12, 1, -1, 0, 0, 0, 7, -6, -3, -5, 9, 3, -3, -2, 3, 3, 0, 0, 0, 0, 0, 0, 7, -6, -3, -5, 9, 10, 5, -10, -14, -1, 27, 19, 17, -20, 2, 3, 18, 9, -3, 0, 0, 0, 0, -8, -11, 6, 17, 5, -14, 1, 6, 0, 2, -4, 0, 0, 7, -6, 4, -11, -1, 18, 9]
theorem hstep63 : plusV (-4) W63 = W64 := by decide +kernel
def W65 : List ℤ := [-83, 11, 2, -17, -11, 11, -6, -10, 6, -19, -9, -19, -39, -13, -33, -20, -1, -25, -27, -62, -9, -25, -16, -3, -23, -42, -47, -20, -8, -13, 0, 0, 0, -6, -3, -5, 2, 3, -3, -2, -4, 3, -3, 0, 0, 0, 0, 0, 0, -6, -3, -5, 2, 3, -9, -17, -21, -8, -1, -9, -33, -27, -15, -25, -17, -26, -55, -2, 0, 0, 0, 0, -11, -2, 17, 5, -14, 1, 6, 0, 2, -4, 0, 0, 0, -6, -3, -11, -1, 4, -10, 3]
theorem hstep64 : plusV (-7) W64 = W65 := by decide +kernel
def W66 : List ℤ := [-24, 2, -6, -5, 11, -6, -4, 6, -7, 3, -13, -9, 5, -20, -8, 11, -7, 21, -32, -28, -19, -4, 9, -5, 0, -23, -26, 10, -7, -11, 0, 0, 0, -3, -5, 2, 9, -3, -2, -4, 9, -3, -2, 0, 0, 0, 0, 0, 0, -3, -5, 2, 9, -3, -5, -15, -2, 5, 15, -9, -21, -9, -18, 7, 4, -25, -11, -4, 0, 0, 0, 0, -2, 6, 5, -14, 1, 6, 0, 2, -4, 0, 0, 0, 0, -3, -5, -1, 4, 2, 6, -3]
theorem hstep65 : plusV (6) W65 = W66 := by decide +kernel
def W67 : List ℤ := [-3, -6, -3, 14, -6, -4, 9, -7, 9, -7, -6, 20, -11, 10, 17, -1, 30, -8, -13, 6, -1, 15, 1, 9, -2, -14, 21, 2, -8, 19, 0, 0, 0, -5, 2, 9, 0, -2, -4, 9, 0, -2, -4, 0, 0, 0, 0, 0, 0, -5, 2, 9, 0, -2, -9, 1, 8, 18, 3, -9, -12, -15, 15, 16, -10, 4, 6, 9, 0, 0, 0, 0, 6, 3, -14, 1, 6, 0, 2, -4, 0, 0, 0, 0, 0, -5, 2, 4, 2, 12, -16, -2]
theorem hstep66 : plusV (3) W66 = W67 := by decide +kernel
def W68 : List ℤ := [88, -3, 8, -1, -4, 9, -2, 9, 3, 4, 25, 14, 25, 45, 9, 40, 7, 27, 31, 76, 20, 11, 19, 13, 21, 41, 65, 7, 24, 17, 0, 0, 0, 2, 9, 0, 3, -4, 9, 0, 3, -4, 9, 0, 0, 0, 0, 0, 0, 2, 9, 0, 3, -4, 11, 13, 23, 8, 11, 8, 41, 20, 35, 10, 29, 31, 55, 0, 0, 0, 0, 0, 3, -8, 1, 6, 0, 2, -4, 0, 0, 0, 0, 0, 0, 2, 9, 2, 12, -6, 7, -4]
theorem hstep67 : plusV (5) W67 = W68 := by decide +kernel
def W69 : List ℤ := [90, 8, -4, -6, 9, -2, 7, 3, 0, 21, 12, 15, 39, 18, 36, 3, 21, 15, 66, 42, 9, 15, 9, 15, 27, 57, 33, 18, 15, 15, 0, 0, 0, 9, 0, 3, -6, 9, 0, 3, -6, 9, 0, 0, 0, 0, 0, 0, 0, 9, 0, 3, -6, 9, 9, 21, 6, 9, 0, 33, 33, 33, 6, 21, 21, 45, 45, 3, 0, 0, 0, 0, -8, 4, 6, 0, 2, -4, 0, 0, 0, 0, 0, 0, 0, 9, 0, 12, -6, 3, 12, 9]
theorem hstep68 : plusV (-2) W68 = W69 := by decide +kernel
def W70 : List ℤ := [-6, -4, 2, 0, -2, 7, -6, 0, 3, -6, 6, -6, -9, 9, -15, 3, -12, -6, -3, 6, 6, -9, -3, 0, -6, -3, 3, -12, 6, -3, 0, 0, 0, 0, 3, -6, 0, 0, 3, -6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, -6, 0, 0, 3, -3, 0, -9, -3, -3, 6, -3, 6, -15, 0, 0, -9, -6, 0, 0, 0, 0, 4, -2, 0, 2, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -6, 3, -6, 0, 0]
theorem hstep69 : plusV (-9) W69 = W70 := by decide +kernel
def W71 : List ℤ := [-15, 2, -4, -2, 7, -6, 0, 3, -6, 6, -6, -9, 9, -21, 3, -12, -6, -3, 6, -33, -9, -3, 0, -6, -3, 3, -30, 6, -3, -15, 0, 0, 0, 3, -6, 0, 0, 3, -6, 0, 0, 3, -6, 0, 0, 0, 0, 0, 0, 3, -6, 0, 0, 3, -3, 0, -9, -3, -3, 6, -12, 6, -21, 0, 0, -9, -15, 0, 0, 0, 0, 0, -2, 4, 2, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -6, 3, -6, 0, 6, 3]
theorem hstep70 : plusV (0) W70 = W71 := by decide +kernel
def W72 : List ℤ := [-66, -4, 0, 4, -6, 0, 0, -6, 0, -12, -12, -6, -30, -18, -18, -12, -12, -18, -48, -30, -6, -6, -12, -12, -18, -42, -24, -12, -18, -6, 0, 0, 0, -6, 0, 0, 0, -6, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, -6, -6, -12, -6, -6, -6, -24, -24, -24, -6, -12, -24, -30, -30, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, -6, 0, 0, -12, -6]
theorem hstep71 : plusV (-3) W71 = W72 := by decide +kernel
def W73 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hstep72 : plusV (6) W72 = W73 := by decide +kernel
end OMA.S_oeis_a005150

-- SeedVector.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
def seedList : List ℕ := [71, 49]
def countVec (l : List ℕ) : List ℤ := (List.range 92).map (fun i => (l.count i : ℤ))
def U0 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U3 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U4 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U6 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U7 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U8 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U9 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U10 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def U11 : List ℤ := [3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1, 3, 0, 0, 0, 0, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 1, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
def U12 : List ℤ := [3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 1, 3, 2, 0, 0, 0, 2, 1, 1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 1, 1, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]
def U13 : List ℤ := [4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 0, 3, 1, 3, 2, 2, 0, 0, 2, 1, 1, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]
def U14 : List ℤ := [5, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 3, 1, 3, 2, 2, 3, 0, 2, 1, 1, 2, 2, 3, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 3, 1, 2, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0]
def U15 : List ℤ := [8, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 5, 1, 3, 2, 2, 3, 8, 2, 1, 1, 2, 2, 3, 7, 0, 2, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 1, 4, 1, 2, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]
def U16 : List ℤ := [11, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 5, 3, 3, 2, 2, 3, 8, 5, 1, 1, 2, 2, 3, 7, 4, 2, 3, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 4, 1, 2, 4, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 1]
theorem u0_eq : countVec seedList = U0 := by decide +kernel
theorem u0_step : stepV U0 = U1 := by decide +kernel
theorem u1_step : stepV U1 = U2 := by decide +kernel
theorem u2_step : stepV U2 = U3 := by decide +kernel
theorem u3_step : stepV U3 = U4 := by decide +kernel
theorem u4_step : stepV U4 = U5 := by decide +kernel
theorem u5_step : stepV U5 = U6 := by decide +kernel
theorem u6_step : stepV U6 = U7 := by decide +kernel
theorem u7_step : stepV U7 = U8 := by decide +kernel
theorem u8_step : stepV U8 = U9 := by decide +kernel
theorem u9_step : stepV U9 = U10 := by decide +kernel
theorem u10_step : stepV U10 = U11 := by decide +kernel
theorem u11_step : stepV U11 = U12 := by decide +kernel
theorem u12_step : stepV U12 = U13 := by decide +kernel
theorem u13_step : stepV U13 = U14 := by decide +kernel
theorem u14_step : stepV U14 = U15 := by decide +kernel
theorem u15_step : stepV U15 = U16 := by decide +kernel
theorem u16_step : stepV U16 = startV := by decide +kernel
theorem seed_advance : stepV^[17] (countVec seedList) = startV := by
  rw [u0_eq]
  change stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (stepV (U0))))))))))))))))) = startV
  rw [u0_step, u1_step, u2_step, u3_step, u4_step, u5_step, u6_step, u7_step, u8_step, u9_step, u10_step, u11_step, u12_step, u13_step, u14_step, u15_step, u16_step]
end OMA.S_oeis_a005150

-- Lift.lean
namespace OMA.S_oeis_a005150
abbrev Vect := ℕ → ℤ
def liftV (v : List ℤ) : Vect := fun i => v[i]?.getD 0
def trans : Vect →ₗ[ℤ] Vect where
  toFun f i := (((pars[i]?.getD []).map f)).sum
  map_add' f g := by
    funext i; change (((pars[i]?.getD []).map (fun j => f j + g j))).sum = ((pars[i]?.getD []).map f).sum + ((pars[i]?.getD []).map g).sum
    induction pars[i]?.getD [] with
    | nil => simp
    | cons j l ih => simp_all [add_add_add_comm]
  map_smul' a f := by
    funext i; change (((pars[i]?.getD []).map (fun j => a * f j))).sum = a * ((pars[i]?.getD []).map f).sum
    induction pars[i]?.getD [] with
    | nil => simp
    | cons j l ih => simp_all [mul_add]
theorem lift_step (v : List ℤ) : liftV (stepV v) = trans (liftV v) := by
  funext i; simp only [liftV, stepV, List.getElem?_map, trans, LinearMap.coe_mk, AddHom.coe_mk]
  cases pars[i]? with
  | none => simp
  | some l => simp [getElem!_def, Option.getD]; rfl
theorem lift_plus (c : ℤ) (v : List ℤ) : liftV (plusV c v) = trans (liftV v) + c • liftV startV := by
  rw [← lift_step]; funext i
  change ((List.zipWith _ (stepV v) startV)[i]?).getD 0 = ((stepV v)[i]?).getD 0 + c * (startV[i]?).getD 0
  have hl : (stepV v).length = startV.length := by simp only [stepV, List.length_map]; decide
  by_cases h : i < (stepV v).length
  · have h' : i < startV.length := hl ▸ h
    simp [List.getElem?_zipWith, List.getElem?_eq_getElem, h, h']
  · have h' : ¬ i < startV.length := hl ▸ h
    simp [List.getElem?_zipWith, List.getElem?_eq_none, Nat.le_of_not_gt h, Nat.le_of_not_gt h']

end OMA.S_oeis_a005150

-- Rec.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
def scEval (h : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c::cs, n => c*h n + scEval h cs (n+1)
def obs (g : Vect →ₗ[ℤ] ℤ) (v : List ℤ) (n : ℕ) := g ((trans^n) (liftV v))
theorem obs_plus (g : Vect →ₗ[ℤ] ℤ) (c : ℤ) (v : List ℤ) (n : ℕ) :
    obs g (plusV c v) n = c * obs g startV n + obs g v (n+1) := by
  simp only [obs, lift_plus, map_add, map_smul, pow_succ, Module.End.mul_apply, smul_eq_mul]; ring
def coeff0 : List ℤ := [1]
theorem obs0 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W0 n = scEval (obs g startV) coeff0 n := by simp [scEval, coeff0, W0]
def coeff1 : List ℤ := (0) :: coeff0
theorem obs1 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W1 n = scEval (obs g startV) coeff1 n := by rw [← hstep0, obs_plus, obs0]; rfl
def coeff2 : List ℤ := (-2) :: coeff1
theorem obs2 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W2 n = scEval (obs g startV) coeff2 n := by rw [← hstep1, obs_plus, obs1]; rfl
def coeff3 : List ℤ := (-2) :: coeff2
theorem obs3 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W3 n = scEval (obs g startV) coeff3 n := by rw [← hstep2, obs_plus, obs2]; rfl
def coeff4 : List ℤ := (0) :: coeff3
theorem obs4 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W4 n = scEval (obs g startV) coeff4 n := by rw [← hstep3, obs_plus, obs3]; rfl
def coeff5 : List ℤ := (4) :: coeff4
theorem obs5 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W5 n = scEval (obs g startV) coeff5 n := by rw [← hstep4, obs_plus, obs4]; rfl
def coeff6 : List ℤ := (3) :: coeff5
theorem obs6 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W6 n = scEval (obs g startV) coeff6 n := by rw [← hstep5, obs_plus, obs5]; rfl
def coeff7 : List ℤ := (-1) :: coeff6
theorem obs7 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W7 n = scEval (obs g startV) coeff7 n := by rw [← hstep6, obs_plus, obs6]; rfl
def coeff8 : List ℤ := (-3) :: coeff7
theorem obs8 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W8 n = scEval (obs g startV) coeff8 n := by rw [← hstep7, obs_plus, obs7]; rfl
def coeff9 : List ℤ := (-2) :: coeff8
theorem obs9 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W9 n = scEval (obs g startV) coeff9 n := by rw [← hstep8, obs_plus, obs8]; rfl
def coeff10 : List ℤ := (0) :: coeff9
theorem obs10 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W10 n = scEval (obs g startV) coeff10 n := by rw [← hstep9, obs_plus, obs9]; rfl
def coeff11 : List ℤ := (0) :: coeff10
theorem obs11 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W11 n = scEval (obs g startV) coeff11 n := by rw [← hstep10, obs_plus, obs10]; rfl
def coeff12 : List ℤ := (0) :: coeff11
theorem obs12 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W12 n = scEval (obs g startV) coeff12 n := by rw [← hstep11, obs_plus, obs11]; rfl
def coeff13 : List ℤ := (3) :: coeff12
theorem obs13 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W13 n = scEval (obs g startV) coeff13 n := by rw [← hstep12, obs_plus, obs12]; rfl
def coeff14 : List ℤ := (6) :: coeff13
theorem obs14 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W14 n = scEval (obs g startV) coeff14 n := by rw [← hstep13, obs_plus, obs13]; rfl
def coeff15 : List ℤ := (1) :: coeff14
theorem obs15 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W15 n = scEval (obs g startV) coeff15 n := by rw [← hstep14, obs_plus, obs14]; rfl
def coeff16 : List ℤ := (-7) :: coeff15
theorem obs16 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W16 n = scEval (obs g startV) coeff16 n := by rw [← hstep15, obs_plus, obs15]; rfl
def coeff17 : List ℤ := (-13) :: coeff16
theorem obs17 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W17 n = scEval (obs g startV) coeff17 n := by rw [← hstep16, obs_plus, obs16]; rfl
def coeff18 : List ℤ := (-1) :: coeff17
theorem obs18 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W18 n = scEval (obs g startV) coeff18 n := by rw [← hstep17, obs_plus, obs17]; rfl
def coeff19 : List ℤ := (8) :: coeff18
theorem obs19 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W19 n = scEval (obs g startV) coeff19 n := by rw [← hstep18, obs_plus, obs18]; rfl
def coeff20 : List ℤ := (9) :: coeff19
theorem obs20 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W20 n = scEval (obs g startV) coeff20 n := by rw [← hstep19, obs_plus, obs19]; rfl
def coeff21 : List ℤ := (8) :: coeff20
theorem obs21 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W21 n = scEval (obs g startV) coeff21 n := by rw [← hstep20, obs_plus, obs20]; rfl
def coeff22 : List ℤ := (-5) :: coeff21
theorem obs22 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W22 n = scEval (obs g startV) coeff22 n := by rw [← hstep21, obs_plus, obs21]; rfl
def coeff23 : List ℤ := (3) :: coeff22
theorem obs23 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W23 n = scEval (obs g startV) coeff23 n := by rw [← hstep22, obs_plus, obs22]; rfl
def coeff24 : List ℤ := (-4) :: coeff23
theorem obs24 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W24 n = scEval (obs g startV) coeff24 n := by rw [← hstep23, obs_plus, obs23]; rfl
def coeff25 : List ℤ := (-16) :: coeff24
theorem obs25 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W25 n = scEval (obs g startV) coeff25 n := by rw [← hstep24, obs_plus, obs24]; rfl
def coeff26 : List ℤ := (-5) :: coeff25
theorem obs26 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W26 n = scEval (obs g startV) coeff26 n := by rw [← hstep25, obs_plus, obs25]; rfl
def coeff27 : List ℤ := (-1) :: coeff26
theorem obs27 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W27 n = scEval (obs g startV) coeff27 n := by rw [← hstep26, obs_plus, obs26]; rfl
def coeff28 : List ℤ := (18) :: coeff27
theorem obs28 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W28 n = scEval (obs g startV) coeff28 n := by rw [← hstep27, obs_plus, obs27]; rfl
def coeff29 : List ℤ := (14) :: coeff28
theorem obs29 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W29 n = scEval (obs g startV) coeff29 n := by rw [← hstep28, obs_plus, obs28]; rfl
def coeff30 : List ℤ := (-2) :: coeff29
theorem obs30 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W30 n = scEval (obs g startV) coeff30 n := by rw [← hstep29, obs_plus, obs29]; rfl
def coeff31 : List ℤ := (-11) :: coeff30
theorem obs31 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W31 n = scEval (obs g startV) coeff31 n := by rw [← hstep30, obs_plus, obs30]; rfl
def coeff32 : List ℤ := (-20) :: coeff31
theorem obs32 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W32 n = scEval (obs g startV) coeff32 n := by rw [← hstep31, obs_plus, obs31]; rfl
def coeff33 : List ℤ := (12) :: coeff32
theorem obs33 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W33 n = scEval (obs g startV) coeff33 n := by rw [← hstep32, obs_plus, obs32]; rfl
def coeff34 : List ℤ := (5) :: coeff33
theorem obs34 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W34 n = scEval (obs g startV) coeff34 n := by rw [← hstep33, obs_plus, obs33]; rfl
def coeff35 : List ℤ := (0) :: coeff34
theorem obs35 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W35 n = scEval (obs g startV) coeff35 n := by rw [← hstep34, obs_plus, obs34]; rfl
def coeff36 : List ℤ := (8) :: coeff35
theorem obs36 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W36 n = scEval (obs g startV) coeff36 n := by rw [← hstep35, obs_plus, obs35]; rfl
def coeff37 : List ℤ := (-10) :: coeff36
theorem obs37 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W37 n = scEval (obs g startV) coeff37 n := by rw [← hstep36, obs_plus, obs36]; rfl
def coeff38 : List ℤ := (9) :: coeff37
theorem obs38 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W38 n = scEval (obs g startV) coeff38 n := by rw [← hstep37, obs_plus, obs37]; rfl
def coeff39 : List ℤ := (4) :: coeff38
theorem obs39 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W39 n = scEval (obs g startV) coeff39 n := by rw [← hstep38, obs_plus, obs38]; rfl
def coeff40 : List ℤ := (-16) :: coeff39
theorem obs40 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W40 n = scEval (obs g startV) coeff40 n := by rw [← hstep39, obs_plus, obs39]; rfl
def coeff41 : List ℤ := (-3) :: coeff40
theorem obs41 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W41 n = scEval (obs g startV) coeff41 n := by rw [← hstep40, obs_plus, obs40]; rfl
def coeff42 : List ℤ := (-4) :: coeff41
theorem obs42 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W42 n = scEval (obs g startV) coeff42 n := by rw [← hstep41, obs_plus, obs41]; rfl
def coeff43 : List ℤ := (-1) :: coeff42
theorem obs43 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W43 n = scEval (obs g startV) coeff43 n := by rw [← hstep42, obs_plus, obs42]; rfl
def coeff44 : List ℤ := (12) :: coeff43
theorem obs44 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W44 n = scEval (obs g startV) coeff44 n := by rw [← hstep43, obs_plus, obs43]; rfl
def coeff45 : List ℤ := (12) :: coeff44
theorem obs45 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W45 n = scEval (obs g startV) coeff45 n := by rw [← hstep44, obs_plus, obs44]; rfl
def coeff46 : List ℤ := (-5) :: coeff45
theorem obs46 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W46 n = scEval (obs g startV) coeff46 n := by rw [← hstep45, obs_plus, obs45]; rfl
def coeff47 : List ℤ := (5) :: coeff46
theorem obs47 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W47 n = scEval (obs g startV) coeff47 n := by rw [← hstep46, obs_plus, obs46]; rfl
def coeff48 : List ℤ := (-5) :: coeff47
theorem obs48 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W48 n = scEval (obs g startV) coeff48 n := by rw [← hstep47, obs_plus, obs47]; rfl
def coeff49 : List ℤ := (-14) :: coeff48
theorem obs49 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W49 n = scEval (obs g startV) coeff49 n := by rw [← hstep48, obs_plus, obs48]; rfl
def coeff50 : List ℤ := (1) :: coeff49
theorem obs50 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W50 n = scEval (obs g startV) coeff50 n := by rw [← hstep49, obs_plus, obs49]; rfl
def coeff51 : List ℤ := (9) :: coeff50
theorem obs51 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W51 n = scEval (obs g startV) coeff51 n := by rw [← hstep50, obs_plus, obs50]; rfl
def coeff52 : List ℤ := (10) :: coeff51
theorem obs52 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W52 n = scEval (obs g startV) coeff52 n := by rw [← hstep51, obs_plus, obs51]; rfl
def coeff53 : List ℤ := (-13) :: coeff52
theorem obs53 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W53 n = scEval (obs g startV) coeff53 n := by rw [← hstep52, obs_plus, obs52]; rfl
def coeff54 : List ℤ := (-13) :: coeff53
theorem obs54 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W54 n = scEval (obs g startV) coeff54 n := by rw [← hstep53, obs_plus, obs53]; rfl
def coeff55 : List ℤ := (-3) :: coeff54
theorem obs55 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W55 n = scEval (obs g startV) coeff55 n := by rw [← hstep54, obs_plus, obs54]; rfl
def coeff56 : List ℤ := (22) :: coeff55
theorem obs56 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W56 n = scEval (obs g startV) coeff56 n := by rw [← hstep55, obs_plus, obs55]; rfl
def coeff57 : List ℤ := (14) :: coeff56
theorem obs57 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W57 n = scEval (obs g startV) coeff57 n := by rw [← hstep56, obs_plus, obs56]; rfl
def coeff58 : List ℤ := (-10) :: coeff57
theorem obs58 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W58 n = scEval (obs g startV) coeff58 n := by rw [← hstep57, obs_plus, obs57]; rfl
def coeff59 : List ℤ := (-19) :: coeff58
theorem obs59 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W59 n = scEval (obs g startV) coeff59 n := by rw [← hstep58, obs_plus, obs58]; rfl
def coeff60 : List ℤ := (-6) :: coeff59
theorem obs60 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W60 n = scEval (obs g startV) coeff60 n := by rw [← hstep59, obs_plus, obs59]; rfl
def coeff61 : List ℤ := (10) :: coeff60
theorem obs61 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W61 n = scEval (obs g startV) coeff61 n := by rw [← hstep60, obs_plus, obs60]; rfl
def coeff62 : List ℤ := (9) :: coeff61
theorem obs62 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W62 n = scEval (obs g startV) coeff62 n := by rw [← hstep61, obs_plus, obs61]; rfl
def coeff63 : List ℤ := (2) :: coeff62
theorem obs63 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W63 n = scEval (obs g startV) coeff63 n := by rw [← hstep62, obs_plus, obs62]; rfl
def coeff64 : List ℤ := (-4) :: coeff63
theorem obs64 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W64 n = scEval (obs g startV) coeff64 n := by rw [← hstep63, obs_plus, obs63]; rfl
def coeff65 : List ℤ := (-7) :: coeff64
theorem obs65 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W65 n = scEval (obs g startV) coeff65 n := by rw [← hstep64, obs_plus, obs64]; rfl
def coeff66 : List ℤ := (6) :: coeff65
theorem obs66 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W66 n = scEval (obs g startV) coeff66 n := by rw [← hstep65, obs_plus, obs65]; rfl
def coeff67 : List ℤ := (3) :: coeff66
theorem obs67 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W67 n = scEval (obs g startV) coeff67 n := by rw [← hstep66, obs_plus, obs66]; rfl
def coeff68 : List ℤ := (5) :: coeff67
theorem obs68 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W68 n = scEval (obs g startV) coeff68 n := by rw [← hstep67, obs_plus, obs67]; rfl
def coeff69 : List ℤ := (-2) :: coeff68
theorem obs69 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W69 n = scEval (obs g startV) coeff69 n := by rw [← hstep68, obs_plus, obs68]; rfl
def coeff70 : List ℤ := (-9) :: coeff69
theorem obs70 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W70 n = scEval (obs g startV) coeff70 n := by rw [← hstep69, obs_plus, obs69]; rfl
def coeff71 : List ℤ := (0) :: coeff70
theorem obs71 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W71 n = scEval (obs g startV) coeff71 n := by rw [← hstep70, obs_plus, obs70]; rfl
def coeff72 : List ℤ := (-3) :: coeff71
theorem obs72 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W72 n = scEval (obs g startV) coeff72 n := by rw [← hstep71, obs_plus, obs71]; rfl
def coeff73 : List ℤ := (6) :: coeff72
theorem obs73 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W73 n = scEval (obs g startV) coeff73 n := by rw [← hstep72, obs_plus, obs72]; rfl
theorem last_zero : W73 = List.replicate 92 (0:ℤ) := by decide +kernel
theorem scalar_recurrence (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : scEval (obs g startV) coeff73 n = 0 := by
  rw [← obs73, obs, last_zero]
  have hz : liftV (List.replicate 92 (0:ℤ)) = 0 := by
    funext i; change ((List.replicate 92 (0:ℤ))[i]?).getD 0 = 0
    rw [List.getElem?_replicate]; split <;> rfl
  rw [hz, map_zero, map_zero]
end OMA.S_oeis_a005150

-- Counts.lean
namespace OMA.S_oeis_a005150
set_option maxHeartbeats 3000000
abbrev cv (l : List ℕ) := liftV (countVec l)
theorem cv_at (l : List ℕ) (i : ℕ) : cv l i = if i < 92 then (l.count i : ℤ) else 0 := by
  simp only [cv, liftV, countVec, List.getElem?_map, List.getElem?_range]
  by_cases h : i < 92
  · have hi : i < (List.range 92).length := by simpa using h
    simp [h, List.getElem?_eq_getElem hi]
  · have hi : (List.range 92).length ≤ i := by simpa using Nat.le_of_not_gt h
    simp [h, List.getElem?_eq_none hi]
theorem cv_app (a b : List ℕ) : cv (a++b) = cv a + cv b := by
  funext i; simp only [Pi.add_apply, cv_at]; split <;> simp [List.count_append]
theorem cv_nil : cv [] = 0 := by funext i; simp [cv_at]
def rowOK (i j : ℕ) := decide ((decay i).count j = (pars[j]?.getD []).count i)
theorem row0 : (List.range 92).all (rowOK 0) = true := by decide +kernel
theorem row1 : (List.range 92).all (rowOK 1) = true := by decide +kernel
theorem row2 : (List.range 92).all (rowOK 2) = true := by decide +kernel
theorem row3 : (List.range 92).all (rowOK 3) = true := by decide +kernel
theorem row4 : (List.range 92).all (rowOK 4) = true := by decide +kernel
theorem row5 : (List.range 92).all (rowOK 5) = true := by decide +kernel
theorem row6 : (List.range 92).all (rowOK 6) = true := by decide +kernel
theorem row7 : (List.range 92).all (rowOK 7) = true := by decide +kernel
theorem row8 : (List.range 92).all (rowOK 8) = true := by decide +kernel
theorem row9 : (List.range 92).all (rowOK 9) = true := by decide +kernel
theorem row10 : (List.range 92).all (rowOK 10) = true := by decide +kernel
theorem row11 : (List.range 92).all (rowOK 11) = true := by decide +kernel
theorem row12 : (List.range 92).all (rowOK 12) = true := by decide +kernel
theorem row13 : (List.range 92).all (rowOK 13) = true := by decide +kernel
theorem row14 : (List.range 92).all (rowOK 14) = true := by decide +kernel
theorem row15 : (List.range 92).all (rowOK 15) = true := by decide +kernel
theorem row16 : (List.range 92).all (rowOK 16) = true := by decide +kernel
theorem row17 : (List.range 92).all (rowOK 17) = true := by decide +kernel
theorem row18 : (List.range 92).all (rowOK 18) = true := by decide +kernel
theorem row19 : (List.range 92).all (rowOK 19) = true := by decide +kernel
theorem row20 : (List.range 92).all (rowOK 20) = true := by decide +kernel
theorem row21 : (List.range 92).all (rowOK 21) = true := by decide +kernel
theorem row22 : (List.range 92).all (rowOK 22) = true := by decide +kernel
theorem row23 : (List.range 92).all (rowOK 23) = true := by decide +kernel
theorem row24 : (List.range 92).all (rowOK 24) = true := by decide +kernel
theorem row25 : (List.range 92).all (rowOK 25) = true := by decide +kernel
theorem row26 : (List.range 92).all (rowOK 26) = true := by decide +kernel
theorem row27 : (List.range 92).all (rowOK 27) = true := by decide +kernel
theorem row28 : (List.range 92).all (rowOK 28) = true := by decide +kernel
theorem row29 : (List.range 92).all (rowOK 29) = true := by decide +kernel
theorem row30 : (List.range 92).all (rowOK 30) = true := by decide +kernel
theorem row31 : (List.range 92).all (rowOK 31) = true := by decide +kernel
theorem row32 : (List.range 92).all (rowOK 32) = true := by decide +kernel
theorem row33 : (List.range 92).all (rowOK 33) = true := by decide +kernel
theorem row34 : (List.range 92).all (rowOK 34) = true := by decide +kernel
theorem row35 : (List.range 92).all (rowOK 35) = true := by decide +kernel
theorem row36 : (List.range 92).all (rowOK 36) = true := by decide +kernel
theorem row37 : (List.range 92).all (rowOK 37) = true := by decide +kernel
theorem row38 : (List.range 92).all (rowOK 38) = true := by decide +kernel
theorem row39 : (List.range 92).all (rowOK 39) = true := by decide +kernel
theorem row40 : (List.range 92).all (rowOK 40) = true := by decide +kernel
theorem row41 : (List.range 92).all (rowOK 41) = true := by decide +kernel
theorem row42 : (List.range 92).all (rowOK 42) = true := by decide +kernel
theorem row43 : (List.range 92).all (rowOK 43) = true := by decide +kernel
theorem row44 : (List.range 92).all (rowOK 44) = true := by decide +kernel
theorem row45 : (List.range 92).all (rowOK 45) = true := by decide +kernel
theorem row46 : (List.range 92).all (rowOK 46) = true := by decide +kernel
theorem row47 : (List.range 92).all (rowOK 47) = true := by decide +kernel
theorem row48 : (List.range 92).all (rowOK 48) = true := by decide +kernel
theorem row49 : (List.range 92).all (rowOK 49) = true := by decide +kernel
theorem row50 : (List.range 92).all (rowOK 50) = true := by decide +kernel
theorem row51 : (List.range 92).all (rowOK 51) = true := by decide +kernel
theorem row52 : (List.range 92).all (rowOK 52) = true := by decide +kernel
theorem row53 : (List.range 92).all (rowOK 53) = true := by decide +kernel
theorem row54 : (List.range 92).all (rowOK 54) = true := by decide +kernel
theorem row55 : (List.range 92).all (rowOK 55) = true := by decide +kernel
theorem row56 : (List.range 92).all (rowOK 56) = true := by decide +kernel
theorem row57 : (List.range 92).all (rowOK 57) = true := by decide +kernel
theorem row58 : (List.range 92).all (rowOK 58) = true := by decide +kernel
theorem row59 : (List.range 92).all (rowOK 59) = true := by decide +kernel
theorem row60 : (List.range 92).all (rowOK 60) = true := by decide +kernel
theorem row61 : (List.range 92).all (rowOK 61) = true := by decide +kernel
theorem row62 : (List.range 92).all (rowOK 62) = true := by decide +kernel
theorem row63 : (List.range 92).all (rowOK 63) = true := by decide +kernel
theorem row64 : (List.range 92).all (rowOK 64) = true := by decide +kernel
theorem row65 : (List.range 92).all (rowOK 65) = true := by decide +kernel
theorem row66 : (List.range 92).all (rowOK 66) = true := by decide +kernel
theorem row67 : (List.range 92).all (rowOK 67) = true := by decide +kernel
theorem row68 : (List.range 92).all (rowOK 68) = true := by decide +kernel
theorem row69 : (List.range 92).all (rowOK 69) = true := by decide +kernel
theorem row70 : (List.range 92).all (rowOK 70) = true := by decide +kernel
theorem row71 : (List.range 92).all (rowOK 71) = true := by decide +kernel
theorem row72 : (List.range 92).all (rowOK 72) = true := by decide +kernel
theorem row73 : (List.range 92).all (rowOK 73) = true := by decide +kernel
theorem row74 : (List.range 92).all (rowOK 74) = true := by decide +kernel
theorem row75 : (List.range 92).all (rowOK 75) = true := by decide +kernel
theorem row76 : (List.range 92).all (rowOK 76) = true := by decide +kernel
theorem row77 : (List.range 92).all (rowOK 77) = true := by decide +kernel
theorem row78 : (List.range 92).all (rowOK 78) = true := by decide +kernel
theorem row79 : (List.range 92).all (rowOK 79) = true := by decide +kernel
theorem row80 : (List.range 92).all (rowOK 80) = true := by decide +kernel
theorem row81 : (List.range 92).all (rowOK 81) = true := by decide +kernel
theorem row82 : (List.range 92).all (rowOK 82) = true := by decide +kernel
theorem row83 : (List.range 92).all (rowOK 83) = true := by decide +kernel
theorem row84 : (List.range 92).all (rowOK 84) = true := by decide +kernel
theorem row85 : (List.range 92).all (rowOK 85) = true := by decide +kernel
theorem row86 : (List.range 92).all (rowOK 86) = true := by decide +kernel
theorem row87 : (List.range 92).all (rowOK 87) = true := by decide +kernel
theorem row88 : (List.range 92).all (rowOK 88) = true := by decide +kernel
theorem row89 : (List.range 92).all (rowOK 89) = true := by decide +kernel
theorem row90 : (List.range 92).all (rowOK 90) = true := by decide +kernel
theorem row91 : (List.range 92).all (rowOK 91) = true := by decide +kernel
theorem row_cert (i : ℕ) (hi : i<92) : (List.range 92).all (rowOK i) = true := by
  interval_cases i <;> first | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7 | exact row8 | exact row9 | exact row10 | exact row11 | exact row12 | exact row13 | exact row14 | exact row15 | exact row16 | exact row17 | exact row18 | exact row19 | exact row20 | exact row21 | exact row22 | exact row23 | exact row24 | exact row25 | exact row26 | exact row27 | exact row28 | exact row29 | exact row30 | exact row31 | exact row32 | exact row33 | exact row34 | exact row35 | exact row36 | exact row37 | exact row38 | exact row39 | exact row40 | exact row41 | exact row42 | exact row43 | exact row44 | exact row45 | exact row46 | exact row47 | exact row48 | exact row49 | exact row50 | exact row51 | exact row52 | exact row53 | exact row54 | exact row55 | exact row56 | exact row57 | exact row58 | exact row59 | exact row60 | exact row61 | exact row62 | exact row63 | exact row64 | exact row65 | exact row66 | exact row67 | exact row68 | exact row69 | exact row70 | exact row71 | exact row72 | exact row73 | exact row74 | exact row75 | exact row76 | exact row77 | exact row78 | exact row79 | exact row80 | exact row81 | exact row82 | exact row83 | exact row84 | exact row85 | exact row86 | exact row87 | exact row88 | exact row89 | exact row90 | exact row91
theorem tally (l : List ℕ) (i : ℕ) (hi : i < 92) : (l.map (cv [i])).sum = (l.count i : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, cv_at, List.count_cons]
    by_cases h : a=i
    · subst a; simp [hi, add_comm]
    · simp [h, Ne.symm h]
theorem cv_single (i : ℕ) (hi : i < 92) : cv (decay i) = trans (cv [i]) := by
  funext j
  change cv (decay i) j = ((pars[j]?.getD []).map (cv [i])).sum
  rw [tally _ i hi, cv_at]; split
  · rename_i hj; exact_mod_cast of_decide_eq_true (List.all_eq_true.mp (row_cert i hi) j (List.mem_range.mpr hj))
  · rename_i hj; have hl : pars.length = 92 := by decide
    rw [List.getElem?_eq_none (by omega : pars.length ≤ j)]; rfl
theorem cv_decay (l : List ℕ) (h : ∀ i ∈ l, i<92) : cv (l.flatMap decay) = trans (cv l) := by
  induction l with
  | nil => simp [cv_nil]
  | cons i l ih =>
    have h₁ := cv_single i (h _ (by simp)); have h₂ := ih (fun j hj => h j (by simp [hj]))
    rw [List.flatMap_cons, cv_app, h₁, h₂, ← map_add, ← cv_app]; rfl

end OMA.S_oeis_a005150

-- Separated.lean
namespace OMA.S_oeis_a005150
private def push (d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(1,d)]
  | (c,e)::r => if d=e then (c+1,e)::r else (1,d)::(c,e)::r
private theorem runs_cons' (d : ℕ) (l : List ℕ) : runs (d::l) = push d (runs l) := rfl
private theorem runs_first (d : ℕ) (l : List ℕ) : ∃ c r, runs (d::l)=(c,d)::r := by
  rw [runs_cons']; cases runs l with
  | nil => exact ⟨1,[],rfl⟩
  | cons p r => obtain ⟨c,e⟩ := p; by_cases h : d=e <;> simp [push,h]
private theorem push_append (d : ℕ) (p : ℕ × ℕ) (r s : List (ℕ × ℕ)) :
    push d ((p::r)++s) = push d (p::r) ++ s := by
  obtain ⟨c,e⟩ := p; by_cases h : d=e <;> simp [push,h]
theorem runs_sep (l r : List ℕ) (h : l.getLast? ≠ r.head?) : runs (l++r)=runs l++runs r := by
  induction l with
  | nil => simp [runs]
  | cons d l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => rfl
      | cons e r =>
        have hd : d ≠ e := by simpa using h
        obtain ⟨c,t,ht⟩ := runs_first e r
        change push d (runs (e::r)) = [(1,d)] ++ runs (e::r)
        rw [ht]; simp [push,hd]
    | cons e l =>
      have hh : (e::l).getLast? ≠ r.head? := by simpa using h
      obtain ⟨c,t,ht⟩ := runs_first e l
      change push d (runs ((e::l)++r)) = push d (runs (e::l)) ++ runs r
      rw [ih hh, ht, push_append]
theorem describe_sep (l r : List ℕ) (h : l.getLast? ≠ r.head?) :
    describe (l++r) = describe l ++ describe r := by simp [describe,runs_sep l r h]
end OMA.S_oeis_a005150

-- Words.lean
namespace OMA.S_oeis_a005150
def ids : ℕ → List ℕ
  | 0 => seedList
  | n+1 => (ids n).flatMap decay
abbrev GoodIDs (l : List ℕ) := ∀ i ∈ l, i<92
theorem decay_info (i : ℕ) (hi : i<92) : chain (decay i) = true ∧ GoodIDs (decay i) ∧ decay i ≠ [] := by
  have h := List.all_eq_true.mp decay_chain_check i (List.mem_range.mpr hi)
  simpa [and_assoc, List.all_eq_true, GoodIDs] using h
theorem ids_good (n : ℕ) : GoodIDs (ids n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro i hi; obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hi; exact (decay_info j (ih j hj)).2.1 i h
theorem ids_cv (n : ℕ) : cv (ids n) = (trans^n) (cv seedList) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ids, cv_decay _ (ids_good n), ih, pow_succ']; rfl
theorem lift_iter (v : List ℤ) (n : ℕ) : liftV (stepV^[n] v) = (trans^n) (liftV v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', lift_step, ih, pow_succ']; rfl
theorem ids_from25 (n : ℕ) : cv (ids (n+17)) = (trans^n) (liftV startV) := by
  rw [ids_cv, pow_add, Module.End.mul_apply, ← seed_advance, lift_iter]

end OMA.S_oeis_a005150

-- ChainWords.lean
namespace OMA.S_oeis_a005150
abbrev Rel (i j : ℕ) := allowed i j = true
theorem chain_iff : ∀ l : List ℕ, chain l = true ↔ l.IsChain Rel
  | [] => by simp [chain]
  | [_] => by simp [chain]
  | i::j::l => by rw [chain, Bool.and_eq_true, chain_iff (j::l), List.isChain_cons_cons]
theorem bound_info {i j : ℕ} (hi : i<92) (hj : j<92) (h : Rel i j) :
    (atom i).getLast? ≠ (atom j).head? ∧ Rel (decay i).getLast! (decay j).head! := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp boundary_check i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simpa [Rel, h] using H
theorem keep_chain : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → (l.flatMap decay).IsChain Rel
  | [], _, _ => by simp
  | [i], hg, _ => by simpa using (chain_iff _).1 (decay_info i (hg i (by simp))).1
  | i::j::l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp)
    have hdi := (decay_info i hi).2.2; have hdj := (decay_info j hj).2.2
    rw [List.flatMap_cons]; apply List.IsChain.append ((chain_iff _).mp (decay_info i hi).1) (keep_chain (j::l) (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht)
    intro x hx y hy
    have hb := (bound_info hi hj hij).2
    simp [List.flatMap_cons, hdj] at hy
    cases ei : decay i with
    | nil => contradiction
    | cons u us =>
      cases ej : decay j with
      | nil => contradiction
      | cons v vs => simp_all [List.getLast?_eq_some_getLast, List.getLast!] <;> assumption
theorem ids_chain (n : ℕ) : (ids n).IsChain Rel := by
  induction n with
  | zero => exact (chain_iff _).mp seed_chain
  | succ n ih => exact keep_chain _ (ids_good n) ih

end OMA.S_oeis_a005150

-- DigitWords.lean
namespace OMA.S_oeis_a005150
theorem alphabet_check : (List.range 92).all (fun i => !(atom i).isEmpty && (atom i).all (fun d => 0 < d && d < 4)) = true := by decide +kernel
theorem alphabet (i : ℕ) (hi : i<92) : atom i ≠ [] ∧ ∀ d ∈ atom i, 0 < d ∧ d < 4 := by
  simpa [List.all_eq_true] using List.all_eq_true.mp alphabet_check i (List.mem_range.mpr hi)
theorem describe_word : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → describe (l.flatMap atom) = (l.flatMap decay).flatMap atom
  | [], _, _ => rfl
  | [i], hg, _ => by simpa using atom_step i (hg i (by simp))
  | i::j::l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp)
    have hn := (alphabet j hj).1
    have h : (atom i).getLast? ≠ ((j::l).flatMap atom).head? := by
      rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hn]; exact (bound_info hi hj hij).1
    rw [List.flatMap_cons, describe_sep _ _ h, atom_step i hi, describe_word (j::l) (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht]
    simp [List.flatMap_cons]
theorem word_digit {l : List ℕ} (hg : GoodIDs l) {d : ℕ} (hd : d ∈ l.flatMap atom) : 0<d ∧ d<4 := by
  obtain ⟨i,hi,hd⟩ := List.mem_flatMap.mp hd; exact (alphabet i (hg i hi)).2 d hd
theorem ids_digits (n : ℕ) : (Nat.digits 10 (a (8+n))).reverse = (ids n).flatMap atom := by
  induction n with
  | zero => exact seed8
  | succ n ih =>
    have ha : a (8+(n+1)) = say (a (8+n)) := by
      unfold a; rw [show 8+(n+1)-1 = (8+n-1)+1 by omega, Function.iterate_succ_apply']
    rw [ha, say, ih, describe_word _ (ids_good n) (ids_chain n)]
    change (Nat.digits 10 (Nat.ofDigits 10 ((ids (n+1)).flatMap atom).reverse)).reverse = _
    rw [Nat.digits_ofDigits, List.reverse_reverse]
    · decide
    · intro d hd; have hh := word_digit (ids_good _) (List.mem_reverse.mp hd); omega
    · intro h hz
      have hm := List.getLast_mem h
      have hh := word_digit (ids_good _) (List.mem_reverse.mp hm); omega

end OMA.S_oeis_a005150

-- Observables.lean
namespace OMA.S_oeis_a005150
def weight (w : ℕ → ℤ) : Vect →ₗ[ℤ] ℤ := ∑ i ∈ Finset.range 92, w i • LinearMap.proj i
theorem weight_at (w : ℕ → ℤ) (v : Vect) : weight w v = ∑ i ∈ Finset.range 92, w i * v i := by simp [weight, LinearMap.sum_apply]
theorem weight_cv (w : ℕ → ℤ) (l : List ℕ) (hg : GoodIDs l) : weight w (cv l) = (l.map w).sum := by
  induction l with
  | nil => simp [cv_nil]
  | cons a l ih =>
    have h := hg a (by simp); have h' := ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))
    rw [show a::l = [a]++l by rfl, cv_app, map_add, h']; change _ + _ = w a + _; congr 1
    rw [weight_at]; trans w a * cv [a] a
    · apply Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr h)
      intro b hb hba; simp [cv_at, hba, Ne.symm hba]
    · simp [cv_at, h]
def digitsL (i : ℕ) : ℤ := (atom i).length
def digitsC (d i : ℕ) : ℤ := (atom i).count d
theorem sum_len (l : List ℕ) : (l.map digitsL).sum = ((l.flatMap atom).length : ℤ) := by induction l <;> simp_all [digitsL]
theorem sum_c (d : ℕ) (l : List ℕ) : (l.map (digitsC d)).sum = ((l.flatMap atom).count d : ℤ) := by induction l <;> simp_all [digitsC,List.count_append]
theorem len_obs (n : ℕ) : obs (weight digitsL) startV n = (len (a (25+n)) : ℤ) := by
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_len, ← ids_digits, List.length_reverse]; rw [show 8+(n+17)=25+n by omega]; rfl
theorem c_obs (d n : ℕ) : obs (weight (digitsC d)) startV n = (c d (a (25+n)) : ℤ) := by
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_c, ← ids_digits, List.count_reverse]; rw [show 8+(n+17)=25+n by omega]; rfl

end OMA.S_oeis_a005150

-- Changes.lean
namespace OMA.S_oeis_a005150
def diff (l : List ℕ) := (l.zip l.tail).countP (fun p => p.1 != p.2)
def nr (l : List ℕ) := diff l + (if l = [] then 0 else 1)
theorem nr_nil : nr [] = 0 := rfl
theorem nr_cons2 (a b : ℕ) (l : List ℕ) : nr (a::b::l) = nr (b::l) + (if a=b then 0 else 1) := by
  by_cases h : a=b <;> simp [nr, diff, List.zip_cons_cons, h, Nat.add_right_comm]
theorem nr_sep (a b : List ℕ) (h : a.getLast? ≠ b.head?) : nr (a++b) = nr a + nr b := by
  induction a with
  | nil => simp [nr_nil]
  | cons u a ih =>
    cases a with
    | nil => cases b with
      | nil => simp [nr_nil]
      | cons w b =>
        have hw : u ≠ w := by simpa using h
        change nr (u::w::b) = 1 + nr (w::b)
        simp [nr_cons2, hw, Nat.add_comm]
    | cons w a =>
      have ih' := ih (by simpa using h)
      change nr (u::w::(a++b)) = nr (u::w::a) + nr b
      rw [nr_cons2, nr_cons2]; change nr (w::(a++b)) = _ at ih'
      omega
def digitsD (i : ℕ) : ℤ := nr (atom i).reverse
theorem sum_d : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → (l.map digitsD).sum = (nr (l.flatMap atom).reverse : ℤ)
  | [], _, _ => by simp [nr_nil]
  | [i], _, _ => by simp [digitsD]
  | i::j::l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp)
    have h : ((j::l).flatMap atom).reverse.getLast? ≠ (atom i).reverse.head? := by
      rw [List.getLast?_reverse, List.head?_reverse, List.flatMap_cons, List.head?_append_of_ne_nil _ (alphabet j hj).1]
      exact Ne.symm (bound_info hi hj hij).1
    rw [List.map_cons, List.sum_cons, sum_d _ (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht]
    change _ = (nr ((atom i ++ (j::l).flatMap atom).reverse) : ℤ)
    rw [List.reverse_append, nr_sep _ _ h]; simp [digitsD, add_comm]

end OMA.S_oeis_a005150

-- RegisteredObs.lean
namespace OMA.S_oeis_a005150
theorem ids_ne_nil (n : ℕ) : ids n ≠ [] := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ih
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (decay_info a (ids_good n a ha)).2.2
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨a,ha,hb⟩ : b ∈ (ids n).flatMap decay)
theorem dc_obs (n : ℕ) : obs (weight digitsD) startV n = (DC (a (25+n)) : ℤ) + 1 := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (ids_ne_nil (n+17))
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (alphabet a (ids_good _ a ha)).1
  have hn := List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨a,ha,hd⟩ : d ∈ (ids (n+17)).flatMap atom)
  have hh := ids_digits (n+17); rw [show 8+(n+17)=25+n by omega] at hh
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_d _ (ids_good _) (ids_chain _)]
  rw [nr, if_neg (by simpa using hn), ← hh, List.reverse_reverse]; rfl

end OMA.S_oeis_a005150

-- ErrorBound.lean
open scoped BigOperators
namespace OMA.S_oeis_a005150
/-- Finite weighted-remainder certificate implies a global geometric error bound. -/
theorem error_bound {b : ℕ} (E : Fin b → ℝ) (e : ℕ → ℝ) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hs : ∑ i, |E i| * R ^ (i : ℕ) ≤ R ^ b)
    (hr : ∀ n, e (n+b) = ∑ i, E i * e (n+(i:ℕ)))
    (hi : ∀ i < b, |e i| ≤ C * R ^ i) : ∀ n, |e n| ≤ C * R ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < b
    · exact hi _ hn
    let t := n-b
    have ht : t+b=n := by dsimp [t]; omega
    rw [← ht, hr]
    calc
      _ ≤ ∑ i : Fin b, |E i * e (t+i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin b, (C*R^t) * (|E i| * R^(i:ℕ)) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]
        have hi' : t+(i:ℕ)<n := by have := i.isLt; omega
        calc
          _ ≤ |E i| * (C*R^(t+(i:ℕ))) := mul_le_mul_of_nonneg_left (ih _ hi') (abs_nonneg _)
          _ = _ := by rw [pow_add]; ring
      _ = (C*R^t) * ∑ i, |E i| * R^(i:ℕ) := (Finset.mul_sum ..).symm
      _ ≤ (C*R^t)*R^b := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [pow_add]; ring
end OMA.S_oeis_a005150

-- RootCert.lean
namespace OMA.S_oeis_a005150
def heval {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | a::l => (a:R)+x*heval x l
theorem heval_coe (x : ℚ) (l : List ℤ) : heval (x : ℝ) l = (heval x l : ℚ) := by induction l <;> simp_all [heval]
theorem heval_cts (l : List ℤ) : Continuous (fun x : ℝ => heval x l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)
def lb : ℚ := 1303577269034296 / 10^15
def ub : ℚ := 1303577269034297 / 10^15
theorem ep_lo : heval lb coeff73 < 0 := by decide +kernel
theorem ep_hi : 0 < heval ub coeff73 := by decide +kernel
theorem root_exists : ∃ x ∈ Set.Icc (lb : ℝ) (ub : ℝ), heval x coeff73 = 0 := by
  have hab : (lb:ℝ) ≤ ub := by exact_mod_cast (by decide +kernel : lb ≤ ub)
  apply intermediate_value_Icc hab (heval_cts coeff73).continuousOn
  rw [heval_coe, heval_coe]; exact ⟨by exact_mod_cast le_of_lt ep_lo, by exact_mod_cast le_of_lt ep_hi⟩

end OMA.S_oeis_a005150

-- Synthetic.lean
namespace OMA.S_oeis_a005150
def evalS (h : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | c::p,n => c*h n + evalS h p (n+1)
def applyQ (x : ℝ) (h : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | _::p,n => heval x p * h n + applyQ x h p (n+1)
theorem cast_evalS (h : ℕ → ℤ) (p : List ℤ) (n : ℕ) : evalS (fun j => (h j : ℝ)) p n = (scEval h p n : ℝ) := by
  induction p generalizing n with
  | nil => simp [evalS, scEval]
  | cons c p ih => simp [evalS, scEval, ih]
theorem div_id (x : ℝ) (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : evalS h p n - heval x p * h n = applyQ x h p (n+1) - x*applyQ x h p n := by
  induction p generalizing n with
  | nil => simp [applyQ, evalS, heval]
  | cons c p ih => simp only [evalS, heval, applyQ]; linarith only [ih (n+1)]
theorem projection_rule (x : ℝ) (h : ℕ → ℝ) (p : List ℤ) (hx : heval x p = 0) (hh : ∀ n, evalS h p n = 0) (n : ℕ) :
    applyQ x h p n = applyQ x h p 0 * x^n := by
  induction n with
  | zero => simp
  | succ n ih => have he := div_id x h p n; rw [hx, hh] at he; rw [pow_succ]; linear_combination x*ih - he

end OMA.S_oeis_a005150

-- Reduce.lean
namespace OMA.S_oeis_a005150
def plusP : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a::p, b::q => (a+b)::plusP p q
theorem plusP_eval (h : ℕ → ℝ) (p q : List ℤ) (n : ℕ) : evalS h (plusP p q) n = evalS h p n + evalS h q n := by
  induction p generalizing q n with
  | nil => simp [plusP, evalS]
  | cons a p ih => cases q with
    | nil => simp [plusP, evalS]
    | cons b q => simp [plusP, evalS, ih]; ring
theorem scaleP_eval (h : ℕ → ℝ) (a : ℤ) (p : List ℤ) (n : ℕ) : evalS h (p.map (a*·)) n = a * evalS h p n := by
  induction p generalizing n with
  | nil => simp [evalS]
  | cons c p ih => simp [evalS, ih]; ring
def timesP (p : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a::q => plusP (p.map (a*·)) (0 :: timesP p q)
theorem timesP_zero (h : ℕ → ℝ) (p q : List ℤ) (hp : ∀ n, evalS h p n = 0) (n : ℕ) : evalS h (timesP p q) n = 0 := by
  induction q generalizing n with
  | nil => rfl
  | cons a q ih => simp [timesP, plusP_eval, scaleP_eval, evalS, hp, ih]
theorem powP_eval (h : ℕ → ℝ) (k n : ℕ) : evalS h (List.replicate k 0 ++ [1]) n = h (n+k) := by
  induction k generalizing n with
  | zero => simp [evalS]
  | succ k ih => rw [List.replicate_succ, List.cons_append,evalS,ih]; simp only [Int.cast_zero, zero_mul, zero_add]; congr 1 <;> omega
def remP : List ℤ := [-15618, -4083, -3252, 21030, 21166, 3300, -5242, -19664, 3230, 12730, 4617, -19879, -41158, -15938, 37176, 54316, 5316, -53065, -32764, 8553, 40363, 4808, -19530, -17595, 22947, 30436, 10416, 21008, -15260, -42612, -30196, -12756, -1947, 40165, 20057, -7589, 20008, -5658, -3968, -16348, -43654, 18801, 42579, 38012, -7234, -52373, -37377, -15768, 29514, 32910, 17497, 26455, -631, -23755, -39002, -27354, 12916, 27955, 18849, -1083, -8642, -6613, -5072, -3910, 2219, 9461, 9881, -258, -10553, -8068, -1022, 4429, 3372]
def quotP : List ℤ := [2603, 1982, 1533, 1166, 896, 689, 525, 401, 311, 236, 179, 142, 103, 83, 59, 49, 32, 28, 18, 15, 9, 9, 4, 4, 2, 2, 0, 1]
theorem reduce_check : plusP remP (timesP coeff73 quotP) = List.replicate 100 0 ++ [1] := by decide +kernel
theorem reduce_time (h : ℕ → ℝ) (hp : ∀ n, evalS h coeff73 n = 0) (n : ℕ) : h (n+100) = evalS h remP n := by rw [← powP_eval h 100 n, ← reduce_check, plusP_eval, timesP_zero _ _ _ hp, add_zero]

end OMA.S_oeis_a005150

-- Interval.lean
namespace OMA.S_oeis_a005150
abbrev RI := ℚ × ℚ
def encl (a : RI) (x : ℝ) := (a.1:ℝ) ≤ x ∧ x ≤ (a.2:ℝ)
def pt (a : ℚ) : RI := (a,a)
def iadd (a b : RI) : RI := (a.1+b.1,a.2+b.2)
def imul (a b : RI) : RI :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))
theorem encl_pt (a : ℚ) : encl (pt a) (a:ℝ) := ⟨le_rfl, le_rfl⟩
theorem encl_add {a b : RI} {x y : ℝ} (h : encl a x) (k : encl b y) : encl (iadd a b) (x+y) := by
  obtain ⟨ha,hb⟩ := h; obtain ⟨hc,hd⟩ := k; simp only [encl,iadd,Rat.cast_add]; constructor <;> linarith
theorem encl_mul {a b : RI} {x y : ℝ} (h : encl a x) (k : encl b y) : encl (imul a b) (x*y) := by
  obtain ⟨ha,hb⟩ := h; obtain ⟨hc,hd⟩ := k
  simp only [encl, imul, Rat.cast_min, Rat.cast_max, Rat.cast_mul, min_le_iff, le_max_iff]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · constructor
    · by_cases hc' : 0 ≤ (b.1:ℝ)
      · exact Or.inl (Or.inl (mul_le_mul ha hc hc' hx))
      · exact Or.inr (Or.inl (le_trans (mul_nonpos_of_nonneg_of_nonpos (hx.trans hb) (le_of_not_ge hc')) (mul_nonneg hx hy)))
    · exact Or.inr (Or.inr (mul_le_mul hb hd hy (hx.trans hb)))
  · constructor
    · exact Or.inr (Or.inl (le_trans (mul_le_mul_of_nonpos_right hb (hc.trans hy)) (mul_le_mul_of_nonneg_left hc hx)))
    · by_cases hd' : (b.2:ℝ) ≤ 0
      · exact Or.inl (Or.inr (le_trans (mul_le_mul_of_nonneg_left hd hx) (mul_le_mul_of_nonpos_right ha hd')))
      · exact Or.inr (Or.inr (le_trans (mul_nonpos_of_nonneg_of_nonpos hx hy) (mul_nonneg (hx.trans hb) (le_of_not_ge hd'))))
  · constructor
    · exact Or.inl (Or.inr (le_trans (mul_le_mul_of_nonpos_left hd (ha.trans hx)) (mul_le_mul_of_nonneg_right ha hy)))
    · by_cases hc' : 0 ≤ (b.1:ℝ)
      · exact Or.inr (Or.inl (le_trans (mul_le_mul_of_nonpos_left hc hx) (mul_le_mul_of_nonneg_right hb hc')))
      · exact Or.inl (Or.inl (le_trans (mul_nonpos_of_nonpos_of_nonneg hx hy) (mul_nonneg_of_nonpos_of_nonpos (ha.trans hx) (le_of_not_ge hc'))))
  · constructor
    · by_cases hd' : (b.2:ℝ) ≤ 0
      · exact Or.inr (Or.inr (le_trans (mul_le_mul_of_nonpos_right hb hd') (mul_le_mul_of_nonpos_left hd hx)))
      · exact Or.inl (Or.inr (le_trans (mul_nonpos_of_nonpos_of_nonneg (ha.trans hx) (le_of_not_ge hd')) (mul_nonneg_of_nonpos_of_nonpos hx hy)))
    · exact Or.inl (Or.inl (le_trans (mul_le_mul_of_nonpos_left hc hx) (mul_le_mul_of_nonpos_right ha (hc.trans hy))))

end OMA.S_oeis_a005150

-- Residual.lean
namespace OMA.S_oeis_a005150
def denomQ (x : ℝ) (p : List ℤ) := applyQ x (fun n => x^n) p 0
noncomputable def amplitude (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) := applyQ x h p 0 / denomQ x p
theorem evalS_pow (x : ℝ) (p : List ℤ) (n : ℕ) : evalS (fun n => x^n) p n = heval x p*x^n := by
  induction p generalizing n with
  | nil => simp [evalS,heval]
  | cons c p ih => simp only [evalS,heval,ih,pow_succ]; ring
theorem evalS_sub (h g : ℕ → ℝ) (A : ℝ) (p : List ℤ) (n : ℕ) : evalS (fun n => h n - A*g n) p n = evalS h p n - A*evalS g p n := by
  induction p generalizing n with
  | nil => simp [evalS]
  | cons c p ih => simp only [evalS,ih]; ring
theorem applyQ_sub (x : ℝ) (h g : ℕ → ℝ) (A : ℝ) (p : List ℤ) (n : ℕ) : applyQ x (fun n => h n - A*g n) p n = applyQ x h p n - A*applyQ x g p n := by
  induction p generalizing n with
  | nil => simp [applyQ]
  | cons c p ih => simp only [applyQ,ih]; ring
noncomputable def residual (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) := fun n => h n - amplitude x p h * x^n
theorem residual_laws (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) (hx : heval x p = 0) (hd : denomQ x p ≠ 0) (hh : ∀ n, evalS h p n = 0) :
    (∀ n, evalS (residual x p h) p n = 0) ∧ (∀ n, applyQ x (residual x p h) p n = 0) := by
  have hz (n : ℕ) : evalS (residual x p h) p n = 0 := by
    unfold residual; rw [evalS_sub h (fun n => x^n), evalS_pow, hx, hh]; ring
  refine ⟨hz, fun n => ?_⟩; rw [projection_rule x _ p hx hz]; suffices H : applyQ x (residual x p h) p 0 = 0 by simp [H]
  unfold residual; rw [applyQ_sub x h (fun n => x^n)]
  change _ - (_ / denomQ x p) * denomQ x p = 0
  rw [div_mul_cancel₀ _ hd, sub_self]

end OMA.S_oeis_a005150

-- Coefficients.lean
namespace OMA.S_oeis_a005150
def qList (x : ℝ) : List ℤ → List ℝ
  | [] => []
  | _::p => heval x p :: qList x p
def dotS (h : ℕ → ℝ) : List ℝ → ℕ → ℝ
  | [], _ => 0
  | c::l, n => c*h n + dotS h l (n+1)
theorem dotQ (h : ℕ → ℝ) (x : ℝ) (p : List ℤ) (n : ℕ) : dotS h (qList x p) n = applyQ x h p n := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih => simp [qList, dotS, applyQ, ih]
theorem dotZ (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : dotS h (p.map (Int.cast : ℤ → ℝ)) n = evalS h p n := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih => simp [dotS, evalS, ih]
def diffC (u v : List ℝ) := List.zipWith (fun a b => a-3372*b) u v
theorem diffC_eval (h : ℕ → ℝ) (u v : List ℝ) (he : u.length = v.length) (n : ℕ) : dotS h (diffC u v) n = dotS h u n - 3372*dotS h v n := by
  induction u generalizing v n with
  | nil =>
    obtain rfl : v=[] := by simpa using he.symm
    simp [diffC,dotS]
  | cons a u ih => cases v with
    | nil => simp at he
    | cons b v => change (a-3372*b)*h n + dotS h (diffC u v) (n+1) = _; rw [ih _ (by simpa using he)]; simp [dotS]; ring
def padded := remP ++ [0]
def ec (x : ℝ) := diffC (padded.map Int.cast) (qList x coeff73)
theorem q_len (x : ℝ) (p : List ℤ) : (qList x p).length = p.length := by induction p <;> simp_all [qList]
theorem pad_eval (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : evalS h (p++[0]) n = evalS h p n := by
  induction p generalizing n with
  | nil => simp [evalS]
  | cons a p ih => simp [evalS,ih]
theorem ec_rule (x : ℝ) (e : ℕ → ℝ) (hp : ∀ n, evalS e coeff73 n = 0) (hq : ∀ n, applyQ x e coeff73 n = 0) (n : ℕ) : e (n+100) = dotS e (ec x) n := by
  rw [ec, diffC_eval, dotQ, dotZ, hq, mul_zero, sub_zero, padded, pad_eval, reduce_time e hp]
  rw [List.length_map,q_len]; decide +kernel

end OMA.S_oeis_a005150

-- Global.lean
namespace OMA.S_oeis_a005150
def normC (r : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::p => |a|+r*normC r p
theorem dot_bound (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (e : ℕ → ℝ) (p : List ℝ) (n : ℕ) (hh : ∀ j < p.length, |e (n+j)| ≤ C*r^(n+j)) : |dotS e p n| ≤ C*r^n*normC r p := by
  induction p generalizing n with
  | nil => simp [dotS,normC]
  | cons a p ih =>
    have h := hh 0 (by simp); simp only [Nat.add_zero] at h
    have ht := ih (n+1) (fun j hj => by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh (j+1) (by simpa using hj))
    simp only [dotS,normC]
    calc
      _ ≤ |a*e n| + |dotS e p (n+1)| := abs_add_le ..
      _ ≤ |a| *(C*r^n)+C*r^(n+1)*normC r p := by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) ht
      _ = _ := by rw [pow_succ]; ring
theorem global_bound (r : ℝ) (hr : 0 < r) (e : ℕ → ℝ) (p : List ℝ) (hlen : p.length ≤ 100) (hn : normC r p ≤ r^100) (he : ∀ n, e (n+100) = dotS e p n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |e n| ≤ C*r^n := by
  let C := ∑ i ∈ Finset.range 100, |e i| / r^i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 100
    · apply (div_le_iff₀ (pow_pos hr n)).mp
      exact Finset.single_le_sum (f := fun i => |e i| / r^i) (fun i _ => by positivity) (Finset.mem_range.mpr h)
    · let t := n-100
      have ht : t+100=n := by dsimp [t]; omega
      rw [← ht, he]; apply (dot_bound r C hr.le hC e p t (fun j hj => ih _ (by omega))).trans
      rw [pow_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hn (by positivity)

end OMA.S_oeis_a005150

-- Table.lean
namespace OMA.S_oeis_a005150
def inside (a b : RI) := decide (b.1 ≤ a.1 ∧ a.2 ≤ b.2)
theorem widen {a b : RI} {z : ℝ} (ha : encl a z) (hb : inside a b = true) : encl b z := by
  obtain ⟨hl,hr⟩ := of_decide_eq_true hb
  exact ⟨(by exact_mod_cast hl : (b.1:ℝ) ≤ a.1).trans ha.1, ha.2.trans (by exact_mod_cast hr)⟩
def checkTab (root : RI) : List ℤ → List RI → Bool
  | [], [a] => inside (pt 0) a
  | c::cs, a::b::bs => inside (iadd (pt c) (imul root b)) a && checkTab root cs (b::bs)
  | _, _ => false
theorem tab_sound {x : ℝ} {r : RI} (hx : encl r x) : ∀ (p : List ℤ) (b : List RI), checkTab r p b = true → List.Forall₂ encl b (heval x p :: qList x p)
  | [], [a], h => .cons (widen (by simpa [heval] using encl_pt 0) h) .nil
  | c::cs, a::b::bs, h => by
    obtain ⟨hh,ht⟩ := (by simpa only [checkTab, Bool.and_eq_true] using h : inside _ _ = true ∧ checkTab _ _ _ = true)
    have ht' := tab_sound hx cs (b::bs) ht
    apply List.Forall₂.cons _ ht'
    apply widen _ hh; simpa [heval] using encl_add (encl_pt (c:ℚ)) (encl_mul hx (by cases ht'; assumption))

end OMA.S_oeis_a005150

-- NormCert.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def QT : List RI := [((mkRat (-489494513) 500000000000000),(mkRat 449289671 500000000000000)), ((mkRat (-920543971042681) 200000000000000),(mkRat (-4602718414893443) 1000000000000000)), ((mkRat (-614739108024151) 500000000000000),(mkRat (-1229477111150269) 1000000000000000)), ((mkRat (-94315714553623) 100000000000000),(mkRat (-943156297947017) 1000000000000000)), ((mkRat 6180564087645043 1000000000000000),(mkRat 1545141184461887 250000000000000)), ((mkRat 3137736550785859 500000000000000),(mkRat 6275473600354961 1000000000000000)), ((mkRat 489220367626003 500000000000000),(mkRat 978441117878531 1000000000000000)), ((mkRat (-775389120679277) 500000000000000),(mkRat (-1550777947838153) 1000000000000000)), ((mkRat (-2896175938597121) 500000000000000),(mkRat (-5792351652028921) 1000000000000000)), ((mkRat 463205423833601 500000000000000),(mkRat 231602755098997 250000000000000)), ((mkRat 1889573776979381 500000000000000),(mkRat 3779147686462439 1000000000000000)), ((mkRat 341204851492381 250000000000000),(mkRat 1364819507615723 1000000000000000)), ((mkRat (-5857098597374817) 1000000000000000),(mkRat (-1171419703880001) 200000000000000)), ((mkRat (-2432859021716743) 200000000000000),(mkRat (-12164295048767699) 1000000000000000)), ((mkRat (-1182188285844821) 250000000000000),(mkRat (-945750619498647) 200000000000000)), ((mkRat 5473878378990533 500000000000000),(mkRat 2736939198295289 250000000000000)), ((mkRat 16069440036722479 1000000000000000),(mkRat 8034720031862577 500000000000000)), ((mkRat 317501706401423 200000000000000),(mkRat 1587508552721401 1000000000000000)), ((mkRat (-3131765481476163) 200000000000000),(mkRat (-1957353423936311) 125000000000000)), ((mkRat (-121385472385141) 12500000000000),(mkRat (-9710837778621503) 1000000000000000)), ((mkRat 1261590811423617 500000000000000),(mkRat 2523181632198251 1000000000000000)), ((mkRat 1190814076893729 100000000000000),(mkRat 11908140776110631 1000000000000000)), ((mkRat 1463772661785413 1000000000000000),(mkRat 1463772667288223 1000000000000000)), ((mkRat (-361324349409179) 62500000000000),(mkRat (-2890594793162777) 500000000000000)), ((mkRat (-520198514628169) 100000000000000),(mkRat (-1300496285760861) 250000000000000)), ((mkRat 3374565920528813 500000000000000),(mkRat 6749131843541743 1000000000000000)), ((mkRat 9012992263789249 1000000000000000),(mkRat 9012992265694857 1000000000000000)), ((mkRat 3078446026265951 1000000000000000),(mkRat 1539223013863889 500000000000000)), ((mkRat 309856815478631 50000000000000),(mkRat 6197136310694011 1000000000000000)), ((mkRat (-890298385568843) 200000000000000),(mkRat (-2225745963491989) 500000000000000)), ((mkRat (-6310133015755807) 500000000000000),(mkRat (-12620266030851719) 1000000000000000)), ((mkRat (-8914136743209723) 1000000000000000),(mkRat (-1114267092837939) 125000000000000)), ((mkRat (-3769731844779837) 1000000000000000),(mkRat (-942432961097879) 250000000000000)), ((mkRat (-295238288924009) 500000000000000),(mkRat (-59047657755013) 100000000000000)), ((mkRat 118209513069889 10000000000000),(mkRat 5910475653608703 500000000000000)), ((mkRat 5999606998964277 1000000000000000),(mkRat 5999606999139563 1000000000000000)), ((mkRat (-1150830515500797) 500000000000000),(mkRat (-2301661030867131) 1000000000000000)), ((mkRat 1476387160137699 250000000000000),(mkRat 295277432032697 50000000000000)), ((mkRat (-200836901770387) 125000000000000),(mkRat (-803347607041987) 500000000000000)), ((mkRat (-49301111712491) 40000000000000),(mkRat (-1232527792751581) 1000000000000000)), ((mkRat (-597636973739711) 125000000000000),(mkRat (-4781095789871133) 1000000000000000)), ((mkRat (-12873111696976191) 1000000000000000),(mkRat (-1609138962117561) 125000000000000)), ((mkRat 5467177490984853 1000000000000000),(mkRat 5467177491012237 1000000000000000)), ((mkRat 6316149369183123 500000000000000),(mkRat 6316149369193621 500000000000000)), ((mkRat 11224726823601343 1000000000000000),(mkRat 70154542647609 6250000000000)), ((mkRat (-2128967144735967) 1000000000000000),(mkRat (-2128967144723621) 1000000000000000)), ((mkRat (-15441330270853607) 1000000000000000),(mkRat (-15441330270844149) 1000000000000000)), ((mkRat (-1384778890164283) 125000000000000),(mkRat (-5539115560653509) 500000000000000)), ((mkRat (-4662731750314331) 1000000000000000),(mkRat (-4662731750308777) 1000000000000000)), ((mkRat 8697043527066439 1000000000000000),(mkRat 2174260881767673 250000000000000)), ((mkRat 9740154134838931 1000000000000000),(mkRat 1948030826968437 200000000000000)), ((mkRat 258525301681277 50000000000000),(mkRat 40394578387719 7812500000000)), ((mkRat 1950499267519439 250000000000000),(mkRat 7801997070079661 1000000000000000)), ((mkRat (-151891978040493) 1000000000000000),(mkRat (-151891978039033) 1000000000000000)), ((mkRat (-1755149501958619) 250000000000000),(mkRat (-3510299003916681) 500000000000000)), ((mkRat (-2304519780244693) 200000000000000),(mkRat (-576129945061131) 50000000000000)), ((mkRat (-8072094498102679) 1000000000000000),(mkRat (-4036047249051019) 500000000000000)), ((mkRat 1890147066444311 500000000000000),(mkRat 378029413288911 100000000000000)), ((mkRat 8269777625744257 1000000000000000),(mkRat 516861101609039 62500000000000)), ((mkRat 5576790726897061 1000000000000000),(mkRat 2788395363448669 500000000000000)), ((mkRat (-40581529299799) 125000000000000),(mkRat (-324652234398181) 1000000000000000)), ((mkRat (-1275203362843741) 500000000000000),(mkRat (-2550406725687323) 1000000000000000)), ((mkRat (-1956467626638541) 1000000000000000),(mkRat (-1956467626638421) 1000000000000000)), ((mkRat (-1500845153650087) 1000000000000000),(mkRat (-1500845153649997) 1000000000000000)), ((mkRat (-1151328110194747) 1000000000000000),(mkRat (-28783202754867) 25000000000000)), ((mkRat 651033053402319 1000000000000000),(mkRat 651033053402369 1000000000000000)), ((mkRat 1400389965416873 500000000000000),(mkRat 1400389965416891 500000000000000)), ((mkRat 2915653733092021 1000000000000000),(mkRat 583130746618409 200000000000000)), ((mkRat (-4043980979857) 62500000000000),(mkRat (-12940739135539) 200000000000000)), ((mkRat (-48720545190247) 15625000000000),(mkRat (-1559057446087899) 500000000000000)), ((mkRat (-2391967830557323) 1000000000000000),(mkRat (-1195983915278659) 500000000000000)), ((mkRat (-300686303657087) 1000000000000000),(mkRat (-75171575914271) 250000000000000)), ((mkRat 162947158629287 125000000000000),(mkRat 1303577269034297 1000000000000000)), ((mkRat 1 1),(mkRat 1 1)), ((mkRat 0 1),(mkRat 0 1))]
def box : RI := (lb,ub)
theorem QT_checked : checkTab box coeff73 QT = true := by decide +kernel
theorem q_encl {x : ℝ} (h : encl box x) : List.Forall₂ encl QT.tail (qList x coeff73) := by
  have hh := tab_sound h _ _ QT_checked
  cases hh with | cons _ ht => exact ht
def ibDiff (l : List ℤ) (bs : List RI) : List RI := List.zipWith (fun z b => iadd (pt (z:ℚ)) (imul (pt (-3372)) b)) l bs
theorem ib_sound (l : List ℤ) (bs : List RI) (v : List ℝ) (h : List.Forall₂ encl bs v) : List.Forall₂ encl (ibDiff l bs) (diffC (l.map Int.cast) v) := by
  induction h generalizing l with
  | nil => cases l <;> exact .nil
  | cons hb ht ih => cases l with
    | nil => exact .nil
    | cons a l =>
      apply List.Forall₂.cons _ (ih l); convert encl_add (encl_pt (a:ℚ)) (encl_mul (encl_pt (-3372)) hb) using 1 <;> push_cast <;> ring
def inorm (r : ℚ) : List RI → ℚ
  | [] => 0
  | a::l => max (-a.1) a.2 + r*inorm r l
theorem inorm_sound {r : ℚ} (hr : 0 ≤ r) {l : List RI} {v : List ℝ} (h : List.Forall₂ encl l v) : normC r v ≤ (inorm r l : ℚ) := by
  induction h with
  | nil => simp [normC,inorm]
  | cons hb ht ih =>
    simp only [inorm,normC,Rat.cast_add,Rat.cast_mul,Rat.cast_max,Rat.cast_neg]
    apply add_le_add _ (mul_le_mul_of_nonneg_left ih (by exact_mod_cast hr))
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using hb.1), hb.2.trans (le_max_right _ _)⟩
def rate : ℚ := 129/100
theorem norm_ok : inorm rate (ibDiff padded QT.tail) ≤ rate^100 := by decide +kernel
theorem rate_bound {x : ℝ} (h : encl box x) : normC rate (ec x) ≤ (rate:ℝ)^100 := by
  have hh := inorm_sound (r:=rate) (by decide +kernel) (ib_sound padded _ _ (q_encl h))
  exact hh.trans (by exact_mod_cast norm_ok)

end OMA.S_oeis_a005150

-- Converge.lean
namespace OMA.S_oeis_a005150
theorem conv (x : ℝ) (hx : encl box x) (hp : heval x coeff73 = 0) (hd : denomQ x coeff73 ≠ 0) (h : ℕ → ℝ) (hh : ∀ n, evalS h coeff73 n = 0) : Filter.Tendsto (fun n => h n / x^n) Filter.atTop (nhds (amplitude x coeff73 h)) := by
  have hr : (0:ℝ) < rate := by norm_num [rate]
  have hxr : (rate:ℝ) < x := lt_of_lt_of_le (by norm_num [box, lb,rate] : (rate:ℝ) < (box.1:ℝ)) hx.1
  have hxp := hr.trans hxr
  obtain ⟨h1,h2⟩ := residual_laws x coeff73 h hp hd hh
  have hl : (ec x).length ≤ 100 := by simp only [ec,diffC,List.length_zipWith,List.length_map,q_len]; decide +kernel
  obtain ⟨C,hC,hb⟩ := global_bound rate hr _ _ hl (rate_bound hx) (ec_rule x _ h1 h2)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hxp.le) ((div_lt_one hxp).mpr hxr)
  apply Metric.tendsto_atTop.mpr; intro ε hε
  have ht' : Filter.Tendsto (fun n : ℕ => C*((rate:ℝ)/x)^n) Filter.atTop (nhds 0) := by simpa using ht.const_mul C
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht'.eventually_lt_const hε)
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  have he : h n / x^n - amplitude x coeff73 h = residual x coeff73 h n / x^n := by unfold residual; field_simp
  rw [he, abs_div, abs_of_pos (pow_pos hxp n)]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (hb n) (pow_pos hxp n).le)
  simpa [div_pow, mul_div_assoc] using hN n hn

end OMA.S_oeis_a005150

-- FastDot.lean
namespace OMA.S_oeis_a005150
def dotI : List ℤ → List ℤ → ℤ
  | a::p,b::q => a*b+dotI p q
  | _,_ => 0
theorem dotI_range (f : ℕ → ℤ) (v : List ℤ) (n : ℕ) (hf : n=v.length) : dotI ((List.range n).map f) v = ∑ i ∈ Finset.range n, f i * liftV v i := by
  induction v generalizing f n with
  | nil => subst n; simp [dotI]
  | cons b q ih => subst n; simp only [List.length_cons, List.range_succ_eq_map, List.map_cons,List.map_map,dotI,Finset.sum_range_succ']
                   rw [ih _ _ rfl]; simp [liftV,add_comm,Function.comp_def]
def wd (f : ℕ → ℤ) := (List.range 92).map f
theorem dotI_weight (w : ℕ → ℤ) (v : List ℤ) (hv : v.length=92) : dotI (wd w) v = weight w (liftV v) := by rw [weight_at, wd, dotI_range _ _ _ hv.symm]

end OMA.S_oeis_a005150

-- Samples.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def ws : List (ℕ → ℤ) := [digitsL, digitsD, digitsC 1, digitsC 2, digitsC 3]
def vals (v : List ℤ) := ws.map (fun w => weight w (liftV v))
def ww : List (List ℤ) := [[2, 32, 27, 42, 34, 28, 24, 18, 14, 12, 9, 10, 10, 7, 12, 10, 6, 4, 4, 2, 16, 14, 8, 5, 12, 8, 5, 8, 6, 3, 17, 23, 26, 20, 16, 14, 10, 7, 7, 23, 28, 20, 15, 21, 24, 18, 12, 10, 8, 5, 7, 13, 18, 14, 8, 6, 5, 10, 8, 6, 3, 6, 7, 11, 16, 12, 7, 9, 14, 10, 6, 5, 32, 27, 42, 34, 28, 24, 18, 14, 12, 9, 10, 10, 7, 12, 10, 6, 4, 4, 2, 1], [1, 19, 16, 26, 21, 17, 14, 12, 9, 7, 6, 6, 5, 5, 7, 6, 5, 3, 2, 2, 9, 8, 7, 4, 6, 6, 4, 4, 4, 3, 10, 12, 16, 13, 10, 8, 7, 5, 4, 13, 16, 14, 10, 12, 14, 12, 9, 6, 5, 4, 4, 8, 10, 9, 7, 4, 3, 7, 5, 4, 3, 4, 3, 7, 9, 8, 6, 5, 8, 7, 5, 3, 19, 16, 26, 21, 17, 14, 12, 9, 7, 6, 6, 5, 5, 7, 6, 5, 3, 2, 2, 1], [0, 14, 10, 20, 13, 13, 11, 8, 6, 6, 3, 4, 5, 3, 6, 6, 3, 2, 3, 1, 8, 9, 4, 2, 7, 4, 2, 5, 4, 1, 6, 11, 13, 8, 8, 7, 5, 4, 4, 10, 15, 10, 6, 10, 13, 11, 5, 6, 5, 3, 3, 6, 10, 9, 4, 4, 4, 5, 5, 4, 1, 2, 3, 5, 9, 7, 3, 4, 8, 6, 3, 3, 14, 10, 20, 13, 13, 11, 8, 6, 6, 3, 4, 5, 3, 6, 6, 3, 2, 3, 1, 0], [2, 12, 14, 14, 17, 10, 11, 7, 6, 4, 5, 3, 4, 3, 4, 3, 2, 1, 1, 1, 4, 3, 2, 1, 4, 3, 2, 1, 1, 1, 6, 8, 8, 9, 5, 6, 4, 2, 1, 9, 8, 6, 6, 7, 7, 4, 5, 2, 2, 1, 3, 4, 5, 3, 2, 0, 0, 2, 1, 1, 1, 1, 3, 3, 4, 3, 2, 3, 3, 2, 1, 1, 11, 13, 13, 16, 9, 10, 6, 5, 3, 4, 2, 3, 2, 3, 2, 1, 0, 0, 0, 0], [0, 6, 3, 8, 4, 5, 2, 3, 2, 2, 1, 3, 1, 1, 2, 1, 1, 1, 0, 0, 4, 2, 2, 2, 1, 1, 1, 2, 1, 1, 5, 4, 5, 3, 3, 1, 1, 1, 2, 4, 5, 4, 3, 4, 4, 3, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 1, 3, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 3, 2, 2, 1, 7, 4, 9, 5, 6, 3, 4, 3, 3, 2, 4, 2, 2, 3, 2, 2, 2, 1, 1, 1]]
theorem ww_cert : ws.map wd = ww := by decide +kernel
theorem fast_vals (v : List ℤ) (h : v.length=92) : vals v = ww.map (fun l => dotI l v) := by rw [← ww_cert]; simp [vals,List.map_map,Function.comp_def, dotI_weight _ _ h]
def V0 : List ℤ := startV
def R0 : List ℤ := [1182, 770, 596, 366, 220]
theorem ok0 : vals V0 = R0 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V1 : List ℤ := [15, 0, 1, 0, 0, 1, 0, 2, 2, 1, 6, 3, 6, 9, 2, 3, 8, 5, 8, 8, 2, 2, 3, 7, 4, 6, 9, 1, 6, 4, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 2, 4, 5, 5, 9, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0]
def R1 : List ℤ := [1540, 1006, 762, 494, 284]
theorem st1 : stepV V0 = V1 := by decide +kernel
theorem ok1 : vals V1 = R1 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V2 : List ℤ := [22, 1, 0, 0, 1, 0, 2, 2, 1, 6, 3, 6, 9, 6, 3, 8, 5, 8, 8, 15, 2, 3, 7, 4, 6, 9, 12, 6, 4, 3, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 4, 6, 5, 9, 9, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 2, 0]
def R2 : List ℤ := [2012, 1303, 1000, 636, 376]
theorem st2 : stepV V1 = V2 := by decide +kernel
theorem ok2 : vals V2 = R2 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V3 : List ℤ := [31, 0, 1, 1, 0, 2, 2, 1, 6, 3, 6, 9, 6, 9, 8, 5, 8, 8, 15, 21, 3, 7, 4, 6, 9, 12, 17, 4, 3, 12, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 6, 8, 9, 9, 14, 16, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 1]
def R3 : List ℤ := [2606, 1705, 1288, 832, 486]
theorem st3 : stepV V2 = V3 := by decide +kernel
theorem ok3 : vals V3 = R3 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V4 : List ℤ := [39, 1, 1, 0, 2, 2, 1, 6, 3, 6, 9, 6, 9, 17, 5, 8, 8, 15, 21, 26, 7, 4, 6, 9, 12, 17, 21, 3, 12, 10, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 8, 11, 9, 14, 16, 21, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 4, 0]
def R4 : List ℤ := [3410, 2231, 1688, 1095, 627]
theorem st4 : stepV V3 = V4 := by decide +kernel
theorem ok4 : vals V4 = R4 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V5 : List ℤ := [53, 1, 1, 2, 2, 1, 6, 3, 6, 9, 7, 9, 17, 17, 8, 8, 15, 21, 26, 32, 4, 6, 9, 12, 17, 21, 25, 12, 10, 11, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 17, 11, 10, 14, 16, 21, 31, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 4, 8, 0]
def R5 : List ℤ := [4462, 2904, 2222, 1423, 817]
theorem st5 : stepV V4 = V5 := by decide +kernel
theorem ok5 : vals V5 = R5 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V6 : List ℤ := [66, 1, 3, 2, 1, 6, 3, 6, 9, 7, 9, 17, 17, 25, 8, 15, 21, 26, 32, 43, 6, 9, 12, 17, 21, 25, 36, 10, 11, 24, 1, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 17, 22, 10, 17, 16, 21, 31, 33, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 5, 8, 5, 0]
def R6 : List ℤ := [5808, 3793, 2884, 1847, 1077]
theorem st6 : stepV V5 = V6 := by decide +kernel
theorem ok6 : vals V6 = R6 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V7 : List ℤ := [86, 3, 3, 1, 6, 3, 6, 9, 7, 9, 17, 17, 25, 29, 15, 21, 26, 32, 43, 51, 9, 12, 17, 21, 25, 36, 45, 11, 24, 21, 2, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 17, 22, 28, 17, 18, 21, 31, 33, 44, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 5, 9, 5, 7, 1]
def R7 : List ℤ := [7586, 4949, 3754, 2440, 1392]
theorem st7 : stepV V6 = V7 := by decide +kernel
theorem ok7 : vals V7 = R7 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V8 : List ℤ := [116, 3, 4, 6, 3, 6, 9, 7, 9, 17, 17, 25, 29, 40, 21, 26, 32, 43, 51, 75, 12, 17, 21, 25, 36, 45, 57, 24, 21, 30, 2, 1, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 17, 22, 28, 38, 18, 27, 31, 33, 44, 64, 0, 1, 1, 1, 3, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 5, 9, 7, 7, 13, 0]
def R8 : List ℤ := [9898, 6442, 4915, 3154, 1829]
theorem st8 : stepV V7 = V8 := by decide +kernel
theorem ok8 : vals V8 = R8 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V9 : List ℤ := [150, 4, 9, 3, 6, 9, 7, 9, 17, 17, 26, 29, 40, 57, 26, 32, 43, 51, 75, 96, 17, 21, 25, 36, 45, 57, 85, 21, 30, 44, 1, 7, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 17, 22, 28, 38, 49, 27, 37, 33, 44, 64, 76, 3, 1, 1, 3, 3, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 5, 9, 7, 9, 13, 15, 0]
def R9 : List ℤ := [12884, 8387, 6364, 4166, 2354]
theorem st9 : stepV V8 = V9 := by decide +kernel
theorem ok9 : vals V9 = R9 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V10 : List ℤ := [196, 9, 7, 6, 9, 7, 9, 17, 17, 26, 29, 40, 57, 71, 32, 43, 51, 75, 96, 117, 21, 25, 36, 45, 57, 85, 94, 30, 44, 49, 7, 3, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 17, 22, 28, 38, 49, 66, 37, 40, 44, 64, 76, 109, 1, 1, 3, 3, 4, 0, 0, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 5, 9, 7, 9, 14, 15, 21, 0]
def R10 : List ℤ := [16774, 10945, 8300, 5366, 3108]
theorem st10 : stepV V9 = V10 := by decide +kernel
theorem ok10 : vals V10 = R10 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V11 : List ℤ := [261, 7, 15, 9, 7, 9, 17, 17, 26, 29, 40, 57, 71, 89, 43, 51, 75, 96, 117, 168, 25, 36, 45, 57, 85, 94, 124, 44, 49, 74, 3, 7, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 17, 22, 28, 38, 49, 66, 85, 40, 58, 64, 76, 109, 138, 1, 3, 3, 4, 9, 0, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 5, 9, 7, 9, 14, 22, 21, 30, 2]
def R11 : List ℤ := [21890, 14264, 10845, 7025, 4020]
theorem st11 : stepV V10 = V11 := by decide +kernel
theorem ok11 : vals V11 = R11 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V12 : List ℤ := [334, 15, 16, 7, 9, 17, 17, 26, 29, 40, 57, 71, 89, 128, 51, 75, 96, 117, 168, 200, 36, 45, 57, 85, 94, 124, 174, 49, 74, 87, 7, 9, 1, 0, 0, 0, 2, 0, 0, 0, 3, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 17, 22, 28, 38, 49, 66, 85, 107, 58, 75, 76, 109, 138, 172, 3, 3, 4, 9, 7, 1, 0, 1, 0, 0, 2, 2, 3, 2, 3, 5, 9, 7, 9, 14, 22, 24, 30, 34, 0]
def R12 : List ℤ := [28528, 18579, 14138, 9119, 5271]
theorem st12 : stepV V11 = V12 := by decide +kernel
theorem ok12 : vals V12 = R12 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V13 : List ℤ := [442, 16, 22, 9, 17, 17, 26, 29, 40, 57, 72, 89, 128, 145, 75, 96, 117, 168, 200, 273, 45, 57, 85, 94, 124, 174, 213, 74, 87, 114, 9, 9, 0, 0, 0, 2, 0, 0, 0, 3, 1, 2, 1, 1, 1, 4, 4, 5, 6, 6, 12, 16, 17, 22, 28, 38, 49, 66, 85, 107, 143, 75, 96, 109, 138, 172, 234, 6, 4, 9, 7, 16, 0, 2, 0, 0, 2, 2, 3, 2, 3, 5, 9, 7, 9, 14, 22, 24, 37, 34, 52, 0]
def R13 : List ℤ := [37158, 24205, 18372, 11925, 6861]
theorem st13 : stepV V12 = V13 := by decide +kernel
theorem ok13 : vals V13 = R13 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V14 : List ℤ := [581, 22, 25, 17, 17, 26, 29, 40, 57, 72, 89, 128, 145, 199, 96, 117, 168, 200, 273, 362, 57, 85, 94, 124, 174, 213, 298, 87, 114, 158, 9, 9, 0, 0, 2, 0, 0, 0, 3, 1, 2, 1, 4, 1, 4, 4, 5, 6, 6, 12, 16, 17, 22, 28, 38, 49, 66, 85, 107, 143, 191, 96, 135, 138, 172, 234, 305, 5, 9, 7, 16, 16, 2, 0, 0, 2, 2, 3, 2, 3, 5, 9, 7, 9, 14, 22, 24, 37, 43, 52, 61, 0]
def R14 : List ℤ := [48410, 31569, 23966, 15495, 8949]
theorem st14 : stepV V13 = V14 := by decide +kernel
theorem ok14 : vals V14 = R14 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V15 : List ℤ := [757, 25, 39, 17, 26, 29, 40, 57, 72, 89, 128, 145, 199, 270, 117, 168, 200, 273, 362, 463, 85, 94, 124, 174, 213, 298, 376, 114, 158, 192, 9, 17, 0, 2, 0, 0, 0, 3, 1, 2, 1, 4, 2, 4, 4, 5, 6, 6, 12, 16, 17, 22, 28, 38, 49, 66, 85, 107, 143, 191, 252, 135, 165, 172, 234, 305, 387, 11, 7, 16, 16, 24, 0, 2, 2, 2, 3, 2, 3, 5, 9, 7, 9, 14, 22, 24, 37, 43, 61, 61, 81, 3]
def R15 : List ℤ := [63138, 41175, 31254, 20259, 11625]
theorem st15 : stepV V14 = V15 := by decide +kernel
theorem ok15 : vals V15 = R15 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V16 : List ℤ := [985, 39, 42, 26, 29, 40, 57, 72, 89, 128, 145, 199, 270, 330, 168, 200, 273, 362, 463, 596, 94, 124, 174, 213, 298, 376, 485, 158, 192, 258, 17, 19, 2, 0, 0, 0, 3, 1, 2, 1, 4, 2, 6, 4, 5, 6, 6, 12, 16, 17, 22, 28, 38, 49, 66, 85, 107, 143, 191, 252, 317, 165, 207, 234, 305, 387, 520, 8, 16, 16, 24, 25, 2, 2, 2, 3, 2, 3, 5, 9, 7, 9, 14, 22, 24, 37, 43, 61, 70, 81, 113, 1]
def R16 : List ℤ := [82350, 53656, 40821, 26320, 15209]
theorem st16 : stepV V15 = V16 := by decide +kernel
theorem ok16 : vals V16 = R16 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V17 : List ℤ := [1281, 42, 65, 29, 40, 57, 72, 89, 128, 145, 201, 270, 330, 466, 200, 273, 362, 463, 596, 788, 124, 174, 213, 298, 376, 485, 645, 192, 258, 340, 19, 30, 0, 0, 0, 3, 1, 2, 1, 4, 2, 6, 5, 5, 6, 6, 12, 16, 17, 22, 28, 38, 49, 66, 85, 107, 143, 191, 252, 317, 408, 207, 283, 305, 387, 520, 674, 20, 16, 24, 25, 41, 2, 4, 3, 2, 3, 5, 9, 7, 9, 14, 22, 24, 37, 43, 61, 70, 98, 113, 136, 2]
def R17 : List ℤ := [107312, 69992, 53113, 34409, 19790]
theorem st17 : stepV V16 = V17 := by decide +kernel
theorem ok17 : vals V17 = R17 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V18 : List ℤ := [1663, 65, 71, 40, 57, 72, 89, 128, 145, 201, 270, 330, 466, 576, 273, 362, 463, 596, 788, 1004, 174, 213, 298, 376, 485, 645, 828, 258, 340, 418, 30, 32, 0, 0, 3, 1, 2, 1, 4, 2, 6, 5, 9, 6, 6, 12, 16, 17, 22, 28, 38, 49, 66, 85, 107, 143, 191, 252, 317, 408, 547, 283, 367, 387, 520, 674, 859, 18, 24, 25, 41, 44, 4, 5, 2, 3, 5, 9, 7, 9, 14, 22, 24, 37, 43, 61, 70, 98, 132, 136, 170, 1]
def R18 : List ℤ := [139984, 91188, 69336, 44827, 25821]
theorem st18 : stepV V17 = V18 := by decide +kernel
theorem ok18 : vals V18 = R18 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V19 : List ℤ := [2190, 71, 105, 57, 72, 89, 128, 145, 201, 270, 330, 466, 576, 758, 362, 463, 596, 788, 1004, 1348, 213, 298, 376, 485, 645, 828, 1095, 340, 418, 571, 32, 42, 0, 3, 1, 2, 1, 4, 2, 6, 5, 9, 8, 6, 12, 16, 17, 22, 28, 38, 49, 66, 85, 107, 143, 191, 252, 317, 408, 547, 693, 367, 472, 520, 674, 859, 1150, 30, 25, 41, 44, 69, 5, 6, 3, 5, 9, 7, 9, 14, 22, 24, 37, 43, 61, 70, 98, 132, 166, 170, 244, 4]
def R19 : List ℤ := [182376, 118873, 90273, 58432, 33671]
theorem st19 : stepV V18 = V19 := by decide +kernel
theorem ok19 : vals V19 = R19 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V20 : List ℤ := [2834, 105, 128, 72, 89, 128, 145, 201, 270, 330, 466, 576, 758, 1007, 463, 596, 788, 1004, 1348, 1720, 298, 376, 485, 645, 828, 1095, 1415, 418, 571, 739, 42, 60, 3, 1, 2, 1, 4, 2, 6, 5, 9, 8, 12, 12, 16, 17, 22, 28, 38, 49, 66, 85, 107, 143, 191, 252, 317, 408, 547, 693, 949, 472, 624, 674, 859, 1150, 1488, 30, 41, 44, 69, 76, 6, 8, 5, 9, 7, 9, 14, 22, 24, 37, 43, 61, 70, 98, 132, 166, 202, 244, 293, 2]
def R20 : List ℤ := [237746, 155018, 117678, 76193, 43875]
theorem st20 : stepV V19 = V20 := by decide +kernel
theorem ok20 : vals V20 = R20 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V21 : List ℤ := [3698, 128, 177, 89, 128, 145, 201, 270, 330, 466, 579, 758, 1007, 1291, 596, 788, 1004, 1348, 1720, 2267, 376, 485, 645, 828, 1095, 1415, 1839, 571, 739, 932, 60, 80, 1, 2, 1, 4, 2, 6, 5, 9, 8, 12, 17, 16, 17, 22, 28, 38, 49, 66, 85, 107, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 624, 813, 859, 1150, 1488, 1931, 50, 44, 69, 76, 111, 8, 11, 9, 7, 9, 14, 22, 24, 37, 43, 61, 70, 98, 132, 166, 202, 286, 293, 411, 6]
def R21 : List ℤ := [310036, 201983, 153518, 99353, 57165]
theorem st21 : stepV V20 = V21 := by decide +kernel
theorem ok21 : vals V21 = R21 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V22 : List ℤ := [4826, 177, 217, 128, 145, 201, 270, 330, 466, 579, 759, 1007, 1291, 1691, 788, 1004, 1348, 1720, 2267, 2936, 485, 645, 828, 1095, 1415, 1839, 2397, 739, 932, 1255, 80, 99, 2, 1, 4, 2, 6, 5, 9, 8, 12, 17, 25, 17, 22, 28, 38, 49, 66, 85, 107, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 813, 1042, 1150, 1488, 1931, 2544, 52, 69, 76, 111, 136, 11, 17, 7, 9, 14, 22, 24, 37, 43, 61, 70, 98, 132, 166, 202, 286, 353, 411, 518, 5]
def R22 : List ℤ := [403966, 263323, 199990, 129347, 74629]
theorem st22 : stepV V21 = V22 := by decide +kernel
theorem ok22 : vals V22 = R22 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V23 : List ℤ := [6280, 217, 305, 145, 201, 270, 330, 466, 579, 759, 1009, 1291, 1691, 2203, 1004, 1348, 1720, 2267, 2936, 3861, 645, 828, 1095, 1415, 1839, 2397, 3136, 932, 1255, 1632, 99, 137, 1, 4, 2, 6, 5, 9, 8, 12, 17, 25, 25, 22, 28, 38, 49, 66, 85, 107, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 1042, 1390, 1488, 1931, 2544, 3291, 81, 76, 111, 136, 188, 17, 18, 9, 14, 22, 24, 37, 43, 61, 70, 98, 132, 166, 202, 286, 353, 491, 518, 678, 9]
def R23 : List ℤ := [526646, 343323, 260671, 168789, 97186]
theorem st23 : stepV V22 = V23 := by decide +kernel
theorem ok23 : vals V23 = R23 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V24 : List ℤ := [8219, 305, 362, 201, 270, 330, 466, 579, 759, 1009, 1292, 1691, 2203, 2843, 1348, 1720, 2267, 2936, 3861, 5011, 828, 1095, 1415, 1839, 2397, 3136, 4090, 1255, 1632, 2073, 137, 155, 4, 2, 6, 5, 9, 8, 12, 17, 25, 25, 34, 28, 38, 49, 66, 85, 107, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 1390, 1800, 1931, 2544, 3291, 4280, 93, 111, 136, 188, 234, 18, 26, 14, 22, 24, 37, 43, 61, 70, 98, 132, 166, 202, 286, 353, 491, 617, 678, 888, 8]
def R24 : List ℤ := [686646, 447405, 340007, 219947, 126692]
theorem st24 : stepV V23 = V24 := by decide +kernel
theorem ok24 : vals V24 = R24 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V25 : List ℤ := [10711, 362, 506, 270, 330, 466, 579, 759, 1009, 1292, 1695, 2203, 2843, 3745, 1720, 2267, 2936, 3861, 5011, 6556, 1095, 1415, 1839, 2397, 3136, 4090, 5312, 1632, 2073, 2782, 155, 219, 2, 6, 5, 9, 8, 12, 17, 25, 25, 34, 45, 38, 49, 66, 85, 107, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 1800, 2348, 2544, 3291, 4280, 5609, 136, 136, 188, 234, 323, 26, 32, 22, 24, 37, 43, 61, 70, 98, 132, 166, 202, 286, 353, 491, 617, 815, 888, 1159, 12]
def R25 : List ℤ := [894810, 583321, 442943, 286629, 165238]
theorem st25 : stepV V24 = V25 := by decide +kernel
theorem ok25 : vals V25 = R25 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V26 : List ℤ := [13952, 506, 632, 330, 466, 579, 759, 1009, 1292, 1695, 2205, 2843, 3745, 4856, 2267, 2936, 3861, 5011, 6556, 8523, 1415, 1839, 2397, 3136, 4090, 5312, 6985, 2073, 2782, 3587, 219, 294, 6, 5, 9, 8, 12, 17, 25, 25, 34, 45, 63, 49, 66, 85, 107, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 2348, 3054, 3291, 4280, 5609, 7271, 161, 188, 234, 323, 388, 32, 48, 24, 37, 43, 61, 70, 98, 132, 166, 202, 286, 353, 491, 617, 815, 1043, 1159, 1495, 17]
def R26 : List ℤ := [1166642, 760493, 577508, 373946, 215188]
theorem st26 : stepV V25 = V26 := by decide +kernel
theorem ok26 : vals V26 = R26 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V27 : List ℤ := [18198, 632, 836, 466, 579, 759, 1009, 1292, 1695, 2205, 2849, 3745, 4856, 6357, 2936, 3861, 5011, 6556, 8523, 11103, 1839, 2397, 3136, 4090, 5312, 6985, 9016, 2782, 3587, 4640, 294, 360, 5, 9, 8, 12, 17, 25, 25, 34, 45, 63, 74, 66, 85, 107, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 3054, 3967, 4280, 5609, 7271, 9521, 222, 234, 323, 388, 538, 48, 56, 37, 43, 61, 70, 98, 132, 166, 202, 286, 353, 491, 617, 815, 1043, 1378, 1495, 1970, 25]
def R27 : List ℤ := [1520986, 991355, 753198, 487068, 280720]
theorem st27 : stepV V26 = V27 := by decide +kernel
theorem ok27 : vals V27 = R27 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V28 : List ℤ := [23700, 836, 1098, 579, 759, 1009, 1292, 1695, 2205, 2849, 3750, 4856, 6357, 8248, 3861, 5011, 6556, 8523, 11103, 14480, 2397, 3136, 4090, 5312, 6985, 9016, 11790, 3587, 4640, 6130, 360, 508, 9, 8, 12, 17, 25, 25, 34, 45, 63, 74, 100, 85, 107, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 3967, 5187, 5609, 7271, 9521, 12361, 279, 323, 388, 538, 680, 56, 85, 43, 61, 70, 98, 132, 166, 202, 286, 353, 491, 617, 815, 1043, 1378, 1789, 1970, 2544, 25]
def R28 : List ℤ := [1982710, 1292152, 981549, 635384, 365777]
theorem st28 : stepV V27 = V28 := by decide +kernel
theorem ok28 : vals V28 = R28 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V29 : List ℤ := [30891, 1098, 1415, 759, 1009, 1292, 1695, 2205, 2849, 3750, 4865, 6357, 8248, 10846, 5011, 6556, 8523, 11103, 14480, 18850, 3136, 4090, 5312, 6985, 9016, 11790, 15413, 4640, 6130, 7914, 508, 631, 8, 12, 17, 25, 25, 34, 45, 63, 74, 100, 130, 107, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 5187, 6747, 7271, 9521, 12361, 16187, 386, 388, 538, 680, 892, 85, 99, 61, 70, 98, 132, 166, 202, 286, 353, 491, 617, 815, 1043, 1378, 1789, 2330, 2544, 3314, 34]
def R29 : List ℤ := [2584304, 1684578, 1279278, 827997, 477029]
theorem st29 : stepV V28 = V29 := by decide +kernel
theorem ok29 : vals V29 = R29 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V30 : List ℤ := [40338, 1415, 1857, 1009, 1292, 1695, 2205, 2849, 3750, 4865, 6365, 8248, 10846, 14027, 6556, 8523, 11103, 14480, 18850, 24677, 4090, 5312, 6985, 9016, 11790, 15413, 19992, 6130, 7914, 10335, 631, 828, 12, 17, 25, 25, 34, 45, 63, 74, 100, 130, 170, 143, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 6747, 8835, 9521, 12361, 16187, 21058, 462, 538, 680, 892, 1183, 99, 146, 70, 98, 132, 166, 202, 286, 353, 491, 617, 815, 1043, 1378, 1789, 2330, 3052, 3314, 4353, 45]
def R30 : List ℤ := [3369156, 2195851, 1667977, 1079630, 621549]
theorem st30 : stepV V29 = V30 := by decide +kernel
theorem ok30 : vals V30 = R30 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V31 : List ℤ := [52518, 1857, 2424, 1292, 1695, 2205, 2849, 3750, 4865, 6365, 8260, 10846, 14027, 18346, 8523, 11103, 14480, 18850, 24677, 32026, 5312, 6985, 9016, 11790, 15413, 19992, 26150, 7914, 10335, 13508, 828, 1091, 17, 25, 25, 34, 45, 63, 74, 100, 130, 170, 217, 191, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 8835, 11482, 12361, 16187, 21058, 27444, 638, 680, 892, 1183, 1514, 146, 169, 98, 132, 166, 202, 286, 353, 491, 617, 815, 1043, 1378, 1789, 2330, 3052, 3945, 4353, 5649, 63]
def R31 : List ℤ := [4391702, 2862243, 2174254, 1406896, 810552]
theorem st31 : stepV V30 = V31 := by decide +kernel
theorem ok31 : vals V31 = R31 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V32 : List ℤ := [68476, 2424, 3149, 1695, 2205, 2849, 3750, 4865, 6365, 8260, 10863, 14027, 18346, 23936, 11103, 14480, 18850, 24677, 32026, 41821, 6985, 9016, 11790, 15413, 19992, 26150, 33982, 10335, 13508, 17577, 1091, 1407, 25, 25, 34, 45, 63, 74, 100, 130, 170, 217, 291, 252, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 11482, 14958, 16187, 21058, 27444, 35841, 810, 892, 1183, 1514, 2003, 169, 244, 132, 166, 202, 286, 353, 491, 617, 815, 1043, 1378, 1789, 2330, 3052, 3945, 5181, 5649, 7378, 74]
def R32 : List ℤ := [5724486, 3731430, 2833629, 1834405, 1056452]
theorem st32 : stepV V31 = V32 := by decide +kernel
theorem ok32 : vals V32 = R32 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V33 : List ℤ := [89277, 3149, 4119, 2205, 2849, 3750, 4865, 6365, 8260, 10863, 14052, 18346, 23936, 31095, 14480, 18850, 24677, 32026, 41821, 54581, 9016, 11790, 15413, 19992, 26150, 33982, 44401, 13508, 17577, 22908, 1407, 1852, 25, 34, 45, 63, 74, 100, 130, 170, 217, 291, 382, 317, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 14958, 19579, 21058, 27444, 35841, 46665, 1062, 1183, 1514, 2003, 2593, 244, 301, 166, 202, 286, 353, 491, 617, 815, 1043, 1378, 1789, 2330, 3052, 3945, 5181, 6740, 7378, 9652, 100]
def R33 : List ℤ := [7462860, 4863965, 3694922, 2390723, 1377215]
theorem st33 : stepV V32 = V33 := by decide +kernel
theorem ok33 : vals V33 = R33 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V34 : List ℤ := [116377, 4119, 5354, 2849, 3750, 4865, 6365, 8260, 10863, 14052, 18371, 23936, 31095, 40630, 18850, 24677, 32026, 41821, 54581, 71049, 11790, 15413, 19992, 26150, 33982, 44401, 57879, 17577, 22908, 29873, 1852, 2396, 34, 45, 63, 74, 100, 130, 170, 217, 291, 382, 487, 408, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 19579, 25437, 27444, 35841, 46665, 60811, 1400, 1514, 2003, 2593, 3393, 301, 410, 202, 286, 353, 491, 617, 815, 1043, 1378, 1789, 2330, 3052, 3945, 5181, 6740, 8785, 9652, 12509, 130]
def R34 : List ℤ := [9727930, 6340426, 4815820, 3116889, 1795221]
theorem st34 : stepV V33 = V34 := by decide +kernel
theorem ok34 : vals V34 = R34 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V35 : List ℤ := [151679, 5354, 6968, 3750, 4865, 6365, 8260, 10863, 14052, 18371, 23970, 31095, 40630, 52832, 24677, 32026, 41821, 54581, 71049, 92647, 15413, 19992, 26150, 33982, 44401, 57879, 75348, 22908, 29873, 39008, 2396, 3085, 45, 63, 74, 100, 130, 170, 217, 291, 382, 487, 625, 547, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 25437, 33201, 35841, 46665, 60811, 79326, 1805, 2003, 2593, 3393, 4420, 410, 503, 286, 353, 491, 617, 815, 1043, 1378, 1789, 2330, 3052, 3945, 5181, 6740, 8785, 11504, 12509, 16340, 170]
def R35 : List ℤ := [12680852, 8265442, 6277803, 4062500, 2340549]
theorem st35 : stepV V34 = V35 := by decide +kernel
theorem ok35 : vals V35 = R35 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V36 : List ℤ := [197864, 6968, 9104, 4865, 6365, 8260, 10863, 14052, 18371, 23970, 31140, 40630, 52832, 69078, 32026, 41821, 54581, 71049, 92647, 121002, 19992, 26150, 33982, 44401, 57879, 75348, 98486, 29873, 39008, 50741, 3085, 4081, 63, 74, 100, 130, 170, 217, 291, 382, 487, 625, 838, 693, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 33201, 43341, 46665, 60811, 79326, 103390, 2385, 2593, 3393, 4420, 5764, 503, 696, 353, 491, 617, 815, 1043, 1378, 1789, 2330, 3052, 3945, 5181, 6740, 8785, 11504, 14905, 16340, 21347, 217]
def R36 : List ℤ := [16530884, 10774772, 8183863, 5296800, 3050221]
theorem st36 : stepV V35 = V36 := by decide +kernel
theorem ok36 : vals V36 = R36 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V37 : List ℤ := [257734, 9104, 11833, 6365, 8260, 10863, 14052, 18371, 23970, 31140, 40693, 52832, 69078, 89905, 41821, 54581, 71049, 92647, 121002, 157196, 26150, 33982, 44401, 57879, 75348, 98486, 128063, 39008, 50741, 66159, 4081, 5281, 74, 100, 130, 170, 217, 291, 382, 487, 625, 838, 1075, 949, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 43341, 56314, 60811, 79326, 103390, 134699, 3080, 3393, 4420, 5764, 7471, 696, 856, 491, 617, 815, 1043, 1378, 1789, 2330, 3052, 3945, 5181, 6740, 8785, 11504, 14905, 19425, 21347, 27680, 291]
def R37 : List ℤ := [21549544, 14045592, 10669039, 6903398, 3977107]
theorem st37 : stepV V36 = V37 := by decide +kernel
theorem ok37 : vals V37 = R37 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V38 : List ℤ := [336045, 11833, 15469, 8260, 10863, 14052, 18371, 23970, 31140, 40693, 52906, 69078, 89905, 117169, 54581, 71049, 92647, 121002, 157196, 205457, 33982, 44401, 57879, 75348, 98486, 128063, 167155, 50741, 66159, 86430, 5281, 6930, 100, 130, 170, 217, 291, 382, 487, 625, 838, 1075, 1436, 1187, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 56314, 73556, 79326, 103390, 134699, 175632, 4018, 4420, 5764, 7471, 9800, 856, 1187, 617, 815, 1043, 1378, 1789, 2330, 3052, 3945, 5181, 6740, 8785, 11504, 14905, 19425, 25428, 27680, 36241, 382]
def R38 : List ℤ := [28091184, 18309581, 13906708, 9000648, 5183828]
theorem st38 : stepV V37 = V38 := by decide +kernel
theorem ok38 : vals V38 = R38 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V39 : List ℤ := [437981, 15469, 20093, 10863, 14052, 18371, 23970, 31140, 40693, 52906, 69178, 89905, 117169, 153067, 71049, 92647, 121002, 157196, 205457, 267343, 44401, 57879, 75348, 98486, 128063, 167155, 217828, 66159, 86430, 112336, 6930, 8977, 130, 170, 217, 291, 382, 487, 625, 838, 1075, 1436, 1812, 1578, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 73556, 95796, 103390, 134699, 175632, 229097, 5258, 5764, 7471, 9800, 12689, 1187, 1473, 815, 1043, 1378, 1789, 2330, 3052, 3945, 5181, 6740, 8785, 11504, 14905, 19425, 25428, 32961, 36241, 47053, 487]
def R39 : List ℤ := [36619162, 23868468, 18129293, 11731820, 6758049]
theorem st39 : stepV V38 = V39 := by decide +kernel
theorem ok39 : vals V39 = R39 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V40 : List ℤ := [570970, 20093, 26332, 14052, 18371, 23970, 31140, 40693, 52906, 69178, 90035, 117169, 153067, 199112, 92647, 121002, 157196, 205457, 267343, 348999, 57879, 75348, 98486, 128063, 167155, 217828, 283878, 86430, 112336, 146645, 8977, 11808, 170, 217, 291, 382, 487, 625, 838, 1075, 1436, 1812, 2416, 2049, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 95796, 125012, 134699, 175632, 229097, 298361, 6839, 7471, 9800, 12689, 16656, 1473, 2002, 1043, 1378, 1789, 2330, 3052, 3945, 5181, 6740, 8785, 11504, 14905, 19425, 25428, 32961, 43171, 47053, 61544, 625]
def R40 : List ℤ := [47736936, 31113307, 23633257, 15294780, 8808899]
theorem st40 : stepV V39 = V40 := by decide +kernel
theorem ok40 : vals V40 = R40 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V41 : List ℤ := [744292, 26332, 34145, 18371, 23970, 31140, 40693, 52906, 69178, 90035, 117339, 153067, 199112, 259802, 121002, 157196, 205457, 267343, 348999, 454432, 75348, 98486, 128063, 167155, 217828, 283878, 370304, 112336, 146645, 191203, 11808, 15265, 217, 291, 382, 487, 625, 838, 1075, 1436, 1812, 2416, 3124, 2655, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 125012, 162748, 175632, 229097, 298361, 389206, 8907, 9800, 12689, 16656, 21566, 2002, 2516, 1378, 1789, 2330, 3052, 3945, 5181, 6740, 8785, 11504, 14905, 19425, 25428, 32961, 43171, 56030, 61544, 80070, 838]
def R41 : List ℤ := [62226614, 40558683, 30806207, 19936176, 11484231]
theorem st41 : stepV V40 = V41 := by decide +kernel
theorem ok41 : vals V41 = R41 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V42 : List ℤ := [970287, 34145, 44703, 23970, 31140, 40693, 52906, 69178, 90035, 117339, 153284, 199112, 259802, 338830, 157196, 205457, 267343, 348999, 454432, 592972, 98486, 128063, 167155, 217828, 283878, 370304, 482185, 146645, 191203, 249156, 15265, 19966, 291, 382, 487, 625, 838, 1075, 1436, 1812, 2416, 3124, 4091, 3497, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 162748, 212416, 229097, 298361, 389206, 507484, 11612, 12689, 16656, 21566, 28334, 2516, 3380, 1789, 2330, 3052, 3945, 5181, 6740, 8785, 11504, 14905, 19425, 25428, 32961, 43171, 56030, 73352, 80070, 104520, 1075]
def R42 : List ℤ := [81117366, 52872612, 40158060, 25989654, 14969652]
theorem st42 : stepV V41 = V42 := by decide +kernel
theorem ok42 : vals V42 = R42 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V43 : List ℤ := [1264817, 44703, 58115, 31140, 40693, 52906, 69178, 90035, 117339, 153284, 199403, 259802, 338830, 441074, 205457, 267343, 348999, 454432, 592972, 772525, 128063, 167155, 217828, 283878, 370304, 482185, 629223, 191203, 249156, 324658, 19966, 26050, 382, 487, 625, 838, 1075, 1436, 1812, 2416, 3124, 4091, 5309, 4557, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 212416, 276799, 298361, 389206, 507484, 660932, 15105, 16656, 21566, 28334, 36661, 3380, 4305, 2330, 3052, 3945, 5181, 6740, 8785, 11504, 14905, 19425, 25428, 32961, 43171, 56030, 73352, 95335, 104520, 136222, 1436]
def R43 : List ℤ := [105745224, 68921280, 52352642, 33878726, 19513856]
theorem st43 : stepV V42 = V43 := by decide +kernel
theorem ok43 : vals V43 = R43 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V44 : List ℤ := [1648806, 58115, 75843, 40693, 52906, 69178, 90035, 117339, 153284, 199403, 260184, 338830, 441074, 575761, 267343, 348999, 454432, 592972, 772525, 1007208, 167155, 217828, 283878, 370304, 482185, 629223, 819744, 249156, 324658, 423585, 26050, 33852, 487, 625, 838, 1075, 1436, 1812, 2416, 3124, 4091, 5309, 6973, 5871, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 276799, 360677, 389206, 507484, 660932, 862282, 19780, 21566, 28334, 36661, 48083, 4305, 5710, 3052, 3945, 5181, 6740, 8785, 11504, 14905, 19425, 25428, 32961, 43171, 56030, 73352, 95335, 124486, 136222, 177582, 1812]
def R44 : List ℤ := [137842560, 89845799, 68240827, 44162056, 25439677]
theorem st44 : stepV V43 = V44 := by decide +kernel
theorem ok44 : vals V44 = R44 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V45 : List ℤ := [2149258, 75843, 98808, 52906, 69178, 90035, 117339, 153284, 199403, 260184, 339317, 441074, 575761, 749528, 348999, 454432, 592972, 772525, 1007208, 1313048, 217828, 283878, 370304, 482185, 629223, 819744, 1068786, 324658, 423585, 552005, 33852, 44232, 625, 838, 1075, 1436, 1812, 2416, 3124, 4091, 5309, 6973, 8995, 7715, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 360677, 470486, 507484, 660932, 862282, 1123523, 25657, 28334, 36661, 48083, 62420, 5710, 7357, 3945, 5181, 6740, 8785, 11504, 14905, 19425, 25428, 32961, 43171, 56030, 73352, 95335, 124486, 162272, 177582, 231387, 2416]
def R45 : List ℤ := [179691598, 117120893, 88959717, 57571828, 33160053]
theorem st45 : stepV V44 = V45 := by decide +kernel
theorem ok45 : vals V45 = R45 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V46 : List ℤ := [2802095, 98808, 128749, 69178, 90035, 117339, 153284, 199403, 260184, 339317, 441699, 575761, 749528, 978222, 454432, 592972, 772525, 1007208, 1313048, 1711914, 283878, 370304, 482185, 629223, 819744, 1068786, 1393817, 423585, 552005, 719187, 44232, 57476, 838, 1075, 1436, 1812, 2416, 3124, 4091, 5309, 6973, 8995, 11806, 10002, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 470486, 613215, 660932, 862282, 1123523, 1464827, 33643, 36661, 48083, 62420, 81553, 7357, 9655, 5181, 6740, 8785, 11504, 14905, 19425, 25428, 32961, 43171, 56030, 73352, 95335, 124486, 162272, 211434, 231387, 301797, 3124]
def R46 : List ℤ := [234241786, 152675897, 115967551, 75046243, 43227992]
theorem st46 : stepV V45 = V46 := by decide +kernel
theorem ok46 : vals V46 = R46 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V47 : List ℤ := [3652377, 128749, 167986, 90035, 117339, 153284, 199403, 260184, 339317, 441699, 576599, 749528, 978222, 1274176, 592972, 772525, 1007208, 1313048, 1711914, 2230779, 370304, 482185, 629223, 819744, 1068786, 1393817, 1815754, 552005, 719187, 938303, 57476, 75197, 1075, 1436, 1812, 2416, 3124, 4091, 5309, 6973, 8995, 11806, 15311, 13114, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 613215, 798991, 862282, 1123523, 1464827, 1909229, 43634, 48083, 62420, 81553, 106165, 9655, 12538, 6740, 8785, 11504, 14905, 19425, 25428, 32961, 43171, 56030, 73352, 95335, 124486, 162272, 211434, 275619, 301797, 393167, 4091]
def R47 : List ℤ := [305351794, 199024985, 151170348, 97830808, 56350638]
theorem st47 : stepV V46 = V47 := by decide +kernel
theorem ok47 : vals V47 = R47 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V48 : List ℤ := [4761222, 167986, 218784, 117339, 153284, 199403, 260184, 339317, 441699, 576599, 750603, 978222, 1274176, 1661758, 772525, 1007208, 1313048, 1711914, 2230779, 2908859, 482185, 629223, 819744, 1068786, 1393817, 1815754, 2368362, 719187, 938303, 1222696, 75197, 97850, 1436, 1812, 2416, 3124, 4091, 5309, 6973, 8995, 11806, 15311, 20087, 17023, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 798991, 1041941, 1123523, 1464827, 1909229, 2489445, 57078, 62420, 81553, 106165, 138404, 12538, 16395, 8785, 11504, 14905, 19425, 25428, 32961, 43171, 56030, 73352, 95335, 124486, 162272, 211434, 275619, 359273, 393167, 512799, 5309]
def R48 : List ℤ := [398049970, 259445679, 197062717, 127529655, 73457598]
theorem st48 : stepV V47 = V48 := by decide +kernel
theorem ok48 : vals V48 = R48 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V49 : List ℤ := [6206753, 218784, 285325, 153284, 199403, 260184, 339317, 441699, 576599, 750603, 979658, 1274176, 1661758, 2166342, 1007208, 1313048, 1711914, 2230779, 2908859, 3791115, 629223, 819744, 1068786, 1393817, 1815754, 2368362, 3085945, 938303, 1222696, 1593375, 97850, 127560, 1812, 2416, 3124, 4091, 5309, 6973, 8995, 11806, 15311, 20087, 26018, 22321, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 1041941, 1358049, 1464827, 1909229, 2489445, 3244519, 74226, 81553, 106165, 138404, 180524, 16395, 21323, 11504, 14905, 19425, 25428, 32961, 43171, 56030, 73352, 95335, 124486, 162272, 211434, 275619, 359273, 468364, 512799, 668018, 6973]
def R49 : List ℤ := [518891358, 338207399, 256889008, 166245780, 95756570]
theorem st49 : stepV V48 = V49 := by decide +kernel
theorem ok49 : vals V49 = R49 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V50 : List ℤ := [8090539, 285325, 372068, 199403, 260184, 339317, 441699, 576599, 750603, 979658, 1275988, 1661758, 2166342, 2822962, 1313048, 1711914, 2230779, 2908859, 3791115, 4942527, 819744, 1068786, 1393817, 1815754, 2368362, 3085945, 4023634, 1222696, 1593375, 2078094, 127560, 166600, 2416, 3124, 4091, 5309, 6973, 8995, 11806, 15311, 20087, 26018, 34127, 28940, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 1358049, 1770459, 1909229, 2489445, 3244519, 4229523, 96864, 106165, 138404, 180524, 235179, 21323, 27899, 14905, 19425, 25428, 32961, 43171, 56030, 73352, 95335, 124486, 162272, 211434, 275619, 359273, 468364, 610649, 668018, 871375, 8995]
def R50 : List ℤ := [676414798, 440876375, 334874131, 216712312, 124828355]
theorem st50 : stepV V49 = V50 := by decide +kernel
theorem ok50 : vals V50 = R50 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V51 : List ℤ := [10547027, 372068, 484728, 260184, 339317, 441699, 576599, 750603, 979658, 1275988, 1664174, 2166342, 2822962, 3681410, 1711914, 2230779, 2908859, 3791115, 4942527, 6442442, 1068786, 1393817, 1815754, 2368362, 3085945, 4023634, 5245059, 1593375, 2078094, 2708305, 166600, 216724, 3124, 4091, 5309, 6973, 8995, 11806, 15311, 20087, 26018, 34127, 44251, 37793, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 1770459, 2307432, 2489445, 3244519, 4229523, 5514626, 126252, 138404, 180524, 235179, 306648, 27899, 36228, 19425, 25428, 32961, 43171, 56030, 73352, 95335, 124486, 162272, 211434, 275619, 359273, 468364, 610649, 795578, 871375, 1135387, 11806]
def R51 : List ℤ := [881752750, 574720096, 436526087, 282504612, 162722051]
theorem st51 : stepV V50 = V51 := by decide +kernel
theorem ok51 : vals V51 = R51 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V52 : List ℤ := [13748699, 484728, 632252, 339317, 441699, 576599, 750603, 979658, 1275988, 1664174, 2169466, 2822962, 3681410, 4797859, 2230779, 2908859, 3791115, 4942527, 6442442, 8399495, 1393817, 1815754, 2368362, 3085945, 4023634, 5245059, 6836242, 2078094, 2708305, 3530434, 216724, 282733, 4091, 5309, 6973, 8995, 11806, 15311, 20087, 26018, 34127, 44251, 57880, 49359, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 2307432, 3009351, 3244519, 4229523, 5514626, 7187525, 164422, 180524, 235179, 306648, 399967, 36228, 47324, 25428, 32961, 43171, 56030, 73352, 95335, 124486, 162272, 211434, 275619, 359273, 468364, 610649, 795578, 1037975, 1135387, 1480559, 15311]
def R52 : List ℤ := [1149440192, 749190052, 569057058, 368261992, 212121142]
theorem st52 : stepV V51 = V52 := by decide +kernel
theorem ok52 : vals V52 = R52 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V53 : List ℤ := [17922926, 632252, 824045, 441699, 576599, 750603, 979658, 1275988, 1664174, 2169466, 2827053, 3681410, 4797859, 6254413, 2908859, 3791115, 4942527, 6442442, 8399495, 10948228, 1815754, 2368362, 3085945, 4023634, 5245059, 6836242, 8913666, 2708305, 3530434, 4602250, 282733, 368836, 5309, 6973, 8995, 11806, 15311, 20087, 26018, 34127, 44251, 57880, 75377, 64164, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 3009351, 3921300, 4229523, 5514626, 7187525, 9369490, 214651, 235179, 306648, 399967, 520956, 47324, 61656, 32961, 43171, 56030, 73352, 95335, 124486, 162272, 211434, 275619, 359273, 468364, 610649, 795578, 1037975, 1352111, 1480559, 1930084, 20087]
def R53 : List ℤ := [1498380104, 976622709, 741802884, 480063032, 276514188]
theorem st53 : stepV V52 = V53 := by decide +kernel
theorem ok53 : vals V53 = R53 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V54 : List ℤ := [23363100, 824045, 1073951, 576599, 750603, 979658, 1275988, 1664174, 2169466, 2827053, 3686719, 4797859, 6254413, 8153918, 3791115, 4942527, 6442442, 8399495, 10948228, 14271472, 2368362, 3085945, 4023634, 5245059, 6836242, 8913666, 11616745, 3530434, 4602250, 6000389, 368836, 479969, 6973, 8995, 11806, 15311, 20087, 26018, 34127, 44251, 57880, 75377, 98291, 83825, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 3921300, 5112108, 5514626, 7187525, 9369490, 12215830, 279430, 306648, 399967, 520956, 679576, 61656, 80285, 43171, 56030, 73352, 95335, 124486, 162272, 211434, 275619, 359273, 468364, 610649, 795578, 1037975, 1352111, 1763292, 1930084, 2515417, 26018]
def R54 : List ℤ := [1953245418, 1273111350, 966992652, 625786818, 360465948]
theorem st54 : stepV V53 = V54 := by decide +kernel
theorem ok54 : vals V54 = R54 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V55 : List ℤ := [30456868, 1073951, 1400644, 750603, 979658, 1275988, 1664174, 2169466, 2827053, 3686719, 4804832, 6254413, 8153918, 10627357, 4942527, 6442442, 8399495, 10948228, 14271472, 18607403, 3085945, 4023634, 5245059, 6836242, 8913666, 11616745, 15146688, 4602250, 6000389, 7820570, 479969, 626743, 8995, 11806, 15311, 20087, 26018, 34127, 44251, 57880, 75377, 98291, 128076, 109069, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 5112108, 6665917, 7187525, 9369490, 12215830, 15920776, 364528, 399967, 520956, 679576, 885701, 80285, 104827, 56030, 73352, 95335, 124486, 162272, 211434, 275619, 359273, 468364, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2515417, 3280081, 34127]
def R55 : List ℤ := [2546222700, 1659593040, 1260561302, 815782154, 469879244]
theorem st55 : stepV V54 = V55 := by decide +kernel
theorem ok55 : vals V55 = R55 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V56 : List ℤ := [39701926, 1400644, 1824554, 979658, 1275988, 1664174, 2169466, 2827053, 3686719, 4804832, 6263408, 8153918, 10627357, 13856193, 6442442, 8399495, 10948228, 14271472, 18607403, 24250057, 4023634, 5245059, 6836242, 8913666, 11616745, 15146688, 19742715, 6000389, 7820570, 10194327, 626743, 815628, 11806, 15311, 20087, 26018, 34127, 44251, 57880, 75377, 98291, 128076, 166949, 142306, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 6665917, 8686291, 9369490, 12215830, 15920776, 20756739, 475344, 520956, 679576, 885701, 1154236, 104827, 136315, 73352, 95335, 124486, 162272, 211434, 275619, 359273, 468364, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3280081, 4274308, 44251]
def R56 : List ℤ := [3319186080, 2163408127, 1643236390, 1063407055, 612542635]
theorem st56 : stepV V55 = V56 := by decide +kernel
theorem ok56 : vals V56 = R56 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V57 : List ℤ := [51754914, 1824554, 2380302, 1275988, 1664174, 2169466, 2827053, 3686719, 4804832, 6263408, 8165724, 10627357, 13856193, 18059187, 8399495, 10948228, 14271472, 18607403, 24250057, 31618635, 5245059, 6836242, 8913666, 11616745, 15146688, 19742715, 25736232, 7820570, 10194327, 13293049, 815628, 1064816, 15311, 20087, 26018, 34127, 44251, 57880, 75377, 98291, 128076, 166949, 217683, 185461, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 8686291, 11325764, 12215830, 15920776, 20756739, 27056682, 619247, 679576, 885701, 1154236, 1505471, 136315, 178179, 95335, 124486, 162272, 211434, 275619, 359273, 468364, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 4274308, 5573356, 57880]
def R57 : List ℤ := [4326816254, 2820174382, 2142072134, 1386263277, 798480843]
theorem st57 : stepV V56 = V57 := by decide +kernel
theorem ok57 : vals V57 = R57 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V58 : List ℤ := [67466490, 2380302, 3100542, 1664174, 2169466, 2827053, 3686719, 4804832, 6263408, 8165724, 10642668, 13856193, 18059187, 23546183, 10948228, 14271472, 18607403, 24250057, 31618635, 41211917, 6836242, 8913666, 11616745, 15146688, 19742715, 25736232, 33552764, 10194327, 13293049, 17322489, 1064816, 1386634, 20087, 26018, 34127, 44251, 57880, 75377, 98291, 128076, 166949, 217683, 283752, 241703, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 11325764, 14763151, 15920776, 20756739, 27056682, 35271100, 807652, 885701, 1154236, 1505471, 1960869, 178179, 231650, 124486, 162272, 211434, 275619, 359273, 468364, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 5573356, 7263808, 75377]
def R58 : List ℤ := [5640348764, 3676315442, 2792379814, 1807079826, 1040889124]
theorem st58 : stepV V57 = V58 := by decide +kernel
theorem ok58 : vals V58 = R58 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V59 : List ℤ := [87947655, 3100542, 4044476, 2169466, 2827053, 3686719, 4804832, 6263408, 8165724, 10642668, 13876280, 18059187, 23546183, 30690943, 14271472, 18607403, 24250057, 31618635, 41211917, 53725297, 8913666, 11616745, 15146688, 19742715, 25736232, 33552764, 43730596, 13293049, 17322489, 22584907, 1386634, 1808747, 26018, 34127, 44251, 57880, 75377, 98291, 128076, 166949, 217683, 283752, 369779, 315513, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 14763151, 19244007, 20756739, 27056682, 35271100, 45977912, 1052650, 1154236, 1505471, 1960869, 2558481, 231650, 302665, 162272, 211434, 275619, 359273, 468364, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 7263808, 9470100, 98291]
def R59 : List ℤ := [7352630884, 4792357553, 3640072450, 2355682460, 1356875974]
theorem st59 : stepV V58 = V59 := by decide +kernel
theorem ok59 : vals V59 = R59 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V60 : List ℤ := [114645139, 4044476, 5270008, 2827053, 3686719, 4804832, 6263408, 8165724, 10642668, 13876280, 18085205, 23546183, 30690943, 40007704, 18607403, 24250057, 31618635, 41211917, 53725297, 70033479, 11616745, 15146688, 19742715, 25736232, 33552764, 43730596, 57015733, 17322489, 22584907, 29442834, 1808747, 2357756, 34127, 44251, 57880, 75377, 98291, 128076, 166949, 217683, 283752, 369779, 482462, 410698, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 19244007, 25086870, 27056682, 35271100, 45977912, 59935919, 1371919, 1505471, 1960869, 2558481, 3332192, 302665, 393922, 211434, 275619, 359273, 468364, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 9470100, 12344149, 128076]
def R60 : List ℤ := [9584715106, 6247206010, 4745111242, 3070805045, 1768798819]
theorem st60 : stepV V59 = V60 := by decide +kernel
theorem ok60 : vals V60 = R60 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V61 : List ℤ := [149451011, 5270008, 6871529, 3686719, 4804832, 6263408, 8165724, 10642668, 13876280, 18085205, 23580310, 30690943, 40007704, 52160167, 24250057, 31618635, 41211917, 53725297, 70033479, 91296582, 15146688, 19742715, 25736232, 33552764, 43730596, 57015733, 74316943, 22584907, 29442834, 38375243, 2357756, 3072614, 44251, 57880, 75377, 98291, 128076, 166949, 217683, 283752, 369779, 482462, 628381, 535688, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 25086870, 32702745, 35271100, 45977912, 59935919, 78134463, 1789223, 1960869, 2558481, 3332192, 4347141, 393922, 514099, 275619, 359273, 468364, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 12344149, 16091962, 166949]
def R61 : List ℤ := [12494412020, 8143731312, 6185610745, 4003042115, 2305759160]
theorem st61 : stepV V60 = V61 := by decide +kernel
theorem ok61 : vals V61 = R61 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V62 : List ℤ := [194818835, 6871529, 8956727, 4804832, 6263408, 8165724, 10642668, 13876280, 18085205, 23580310, 30735194, 40007704, 52160167, 67980653, 31618635, 41211917, 53725297, 70033479, 91296582, 119009473, 19742715, 25736232, 33552764, 43730596, 57015733, 74316943, 96879262, 29442834, 38375243, 50029533, 3072614, 4006589, 57880, 75377, 98291, 128076, 166949, 217683, 283752, 369779, 482462, 628381, 819440, 698630, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 32702745, 42631572, 45977912, 59935919, 78134463, 101846823, 2330648, 2558481, 3332192, 4347141, 5663930, 514099, 669541, 359273, 468364, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 16091962, 20977567, 217683]
def R62 : List ℤ := [16287462624, 10615951838, 8063462631, 5218262473, 3005737520]
theorem st62 : stepV V61 = V62 := by decide +kernel
theorem ok62 : vals V62 = R62 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V63 : List ℤ := [253963387, 8956727, 11676361, 6263408, 8165724, 10642668, 13876280, 18085205, 23580310, 30735194, 40065584, 52160167, 67980653, 88634368, 41211917, 53725297, 70033479, 91296582, 119009473, 155140802, 25736232, 33552764, 43730596, 57015733, 74316943, 96879262, 126295758, 38375243, 50029533, 65218193, 4006589, 5221985, 75377, 98291, 128076, 166949, 217683, 283752, 369779, 482462, 628381, 819440, 1068409, 909728, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 42631572, 55570919, 59935919, 78134463, 101846823, 132774135, 3040943, 3332192, 4347141, 5663930, 7385628, 669541, 873372, 468364, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 20977567, 27346026, 283752]
def R63 : List ℤ := [21231903676, 13838734006, 10511273604, 6802411151, 3918218921]
theorem st63 : stepV V62 = V63 := by decide +kernel
theorem ok63 : vals V63 = R63 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V64 : List ℤ := [331058749, 11676361, 15220135, 8165724, 10642668, 13876280, 18085205, 23580310, 30735194, 40065584, 52235544, 67980653, 88634368, 115528860, 53725297, 70033479, 91296582, 119009473, 155140802, 202234863, 33552764, 43730596, 57015733, 74316943, 96879262, 126295758, 164623397, 50029533, 65218193, 85013404, 5221985, 6807149, 98291, 128076, 166949, 217683, 283752, 369779, 482462, 628381, 819440, 1068409, 1392190, 1187225, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 55570919, 72443965, 78134463, 101846823, 132774135, 173076757, 3960573, 4347141, 5663930, 7385628, 9626268, 873372, 1137905, 610649, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 27346026, 35646252, 369779]
def R64 : List ℤ := [27677468012, 18039866103, 13702309311, 8867467178, 5107691523]
theorem st64 : stepV V63 = V64 := by decide +kernel
theorem ok64 : vals V64 = R64 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V65 : List ℤ := [431564997, 15220135, 19842085, 10642668, 13876280, 18085205, 23580310, 30735194, 40065584, 52235544, 68078944, 88634368, 115528860, 150604559, 70033479, 91296582, 119009473, 155140802, 202234863, 263637904, 43730596, 57015733, 74316943, 96879262, 126295758, 164623397, 214617286, 65218193, 85013404, 110822437, 6807149, 8874664, 128076, 166949, 217683, 283752, 369779, 482462, 628381, 819440, 1068409, 1392190, 1815606, 1546232, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 140193810, 72443965, 94437223, 101846823, 132774135, 173076757, 225615728, 5166581, 5663930, 7385628, 9626268, 12549733, 1137905, 1484021, 795578, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 32568011, 35646252, 46472276, 482462]
def R65 : List ℤ := [36079732206, 23516328594, 17862036048, 11559433288, 6658262870]
theorem st65 : stepV V64 = V65 := by decide +kernel
theorem ok65 : vals V65 = R65 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V66 : List ℤ := [562572796, 19842085, 25862803, 13876280, 18085205, 23580310, 30735194, 40065584, 52235544, 68078944, 88762444, 115528860, 150604559, 196329237, 91296582, 119009473, 155140802, 202234863, 263637904, 343652187, 57015733, 74316943, 96879262, 126295758, 164623397, 214617286, 279752116, 85013404, 110822437, 144469307, 8874664, 11566322, 166949, 217683, 283752, 369779, 482462, 628381, 819440, 1068409, 1392190, 1815606, 2365672, 2016712, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 140193810, 182776636, 94437223, 123098247, 132774135, 173076757, 225615728, 294113628, 6732339, 7385628, 9626268, 12549733, 16358040, 1484021, 1933483, 1037975, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 32568011, 42453401, 46472276, 60571098, 628381]
def R66 : List ℤ := [47032657188, 30655383250, 23284478803, 15068584916, 8679593469]
theorem st66 : stepV V65 = V66 := by decide +kernel
theorem ok66 : vals V66 = R66 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V67 : List ℤ := [733361219, 25862803, 33718365, 18085205, 23580310, 30735194, 40065584, 52235544, 68078944, 88762444, 115695809, 150604559, 196329237, 255919979, 119009473, 155140802, 202234863, 263637904, 343652187, 448006596, 74316943, 96879262, 126295758, 164623397, 214617286, 279752116, 364692411, 110822437, 144469307, 188325291, 11566322, 15081204, 217683, 283752, 369779, 482462, 628381, 819440, 1068409, 1392190, 1815606, 2365672, 3085121, 2627984, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 140193810, 182776636, 238246907, 123098247, 160481067, 173076757, 225615728, 294113628, 383395991, 8777818, 9626268, 12549733, 16358040, 21326106, 1933483, 2521996, 1352111, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 32568011, 42453401, 55346940, 60571098, 78970220, 819440]
def R67 : List ℤ := [61310766500, 39961658023, 30353168325, 19643125285, 11314472890]
theorem st67 : stepV V66 = V67 := by decide +kernel
theorem ok67 : vals V67 = R67 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V68 : List ℤ := [955994229, 33718365, 43948008, 23580310, 30735194, 40065584, 52235544, 68078944, 88762444, 115695809, 150822242, 196329237, 255919979, 333626759, 155140802, 202234863, 263637904, 343652187, 448006596, 583981602, 96879262, 126295758, 164623397, 214617286, 279752116, 364692411, 475403674, 144469307, 188325291, 245487006, 15081204, 19654999, 283752, 369779, 482462, 628381, 819440, 1068409, 1392190, 1815606, 2365672, 3085121, 4020174, 3426618, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 140193810, 182776636, 238246907, 310575027, 160481067, 209186761, 225615728, 294113628, 383395991, 499785756, 11441874, 12549733, 16358040, 21326106, 27796286, 2521996, 3285594, 1763292, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 32568011, 42453401, 55346940, 72137420, 78970220, 102932669, 1068409]
def R68 : List ℤ := [79923316046, 52093099573, 39567723260, 25606275696, 14749317090]
theorem st68 : stepV V67 = V68 := by decide +kernel
theorem ok68 : vals V68 = R68 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V69 : List ℤ := [1246204472, 43948008, 57298675, 30735194, 40065584, 52235544, 68078944, 88762444, 115695809, 150822242, 196612989, 255919979, 333626759, 434892918, 202234863, 263637904, 343652187, 448006596, 583981602, 761282011, 126295758, 164623397, 214617286, 279752116, 364692411, 475403674, 619707840, 188325291, 245487006, 320031578, 19654999, 25627354, 369779, 482462, 628381, 819440, 1068409, 1392190, 1815606, 2365672, 3085121, 4020174, 5242224, 4467028, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 140193810, 182776636, 238246907, 310575027, 404869781, 209186761, 272697366, 294113628, 383395991, 499785756, 651509415, 14915405, 16358040, 21326106, 27796286, 36240361, 3285594, 4285288, 2298920, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 32568011, 42453401, 55346940, 72137420, 94051424, 102932669, 134188032, 1392190]
def R69 : List ℤ := [104186199146, 67907386550, 51579530146, 33379784410, 19226884590]
theorem st69 : stepV V68 = V69 := by decide +kernel
theorem ok69 : vals V69 = R69 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V70 : List ℤ := [1624531139, 57298675, 74683202, 40065584, 52235544, 68078944, 88762444, 115695809, 150822242, 196612989, 256289758, 333626759, 434892918, 566927274, 263637904, 343652187, 448006596, 583981602, 761282011, 992385048, 164623397, 214617286, 279752116, 364692411, 475403674, 619707840, 807869353, 245487006, 320031578, 417167051, 25627354, 33403893, 482462, 628381, 819440, 1068409, 1392190, 1815606, 2365672, 3085121, 4020174, 5242224, 6832700, 5821763, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 140193810, 182776636, 238246907, 310575027, 404869781, 527760537, 272697366, 355479466, 383395991, 499785756, 651509415, 849297920, 19443161, 21326106, 27796286, 36240361, 47233602, 4285288, 5584514, 2995386, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 32568011, 42453401, 55346940, 72137420, 94051424, 122587668, 134188032, 174921550, 1815606]
def R70 : List ℤ := [135814773100, 88522531534, 67237912802, 43513168749, 25063691549]
theorem st70 : stepV V69 = V70 := by decide +kernel
theorem ok70 : vals V70 = R70 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V71 : List ℤ := [2117697881, 74683202, 97364259, 52235544, 68078944, 88762444, 115695809, 150822242, 196612989, 256289758, 334109221, 434892918, 566927274, 739041578, 343652187, 448006596, 583981602, 761282011, 992385048, 1293649677, 214617286, 279752116, 364692411, 475403674, 619707840, 807869353, 1053079407, 320031578, 417167051, 543811726, 33403893, 43543432, 628381, 819440, 1068409, 1392190, 1815606, 2365672, 3085121, 4020174, 5242224, 6832700, 8906884, 7591729, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 140193810, 182776636, 238246907, 310575027, 404869781, 527760537, 687995253, 355479466, 463398493, 499785756, 651509415, 849297920, 1107125354, 25346280, 27796286, 36240361, 47233602, 61583963, 5584514, 7280674, 3906824, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 32568011, 42453401, 55346940, 72137420, 94051424, 122587668, 159815386, 174921550, 228022966, 2365672]
def R71 : List ℤ := [177045063068, 115395972478, 87649867697, 56722683014, 32672512357]
theorem st71 : stepV V70 = V71 := by decide +kernel
theorem ok71 : vals V71 = R71 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V72 : List ℤ := [2760581977, 97364259, 126918746, 68078944, 88762444, 115695809, 150822242, 196612989, 256289758, 334109221, 435521299, 566927274, 739041578, 963360027, 448006596, 583981602, 761282011, 992385048, 1293649677, 1686376168, 279752116, 364692411, 475403674, 619707840, 807869353, 1053079407, 1372805933, 417167051, 543811726, 708914937, 43543432, 56770749, 819440, 1068409, 1392190, 1815606, 2365672, 3085121, 4020174, 5242224, 6832700, 8906884, 11611903, 9893550, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 140193810, 182776636, 238246907, 310575027, 404869781, 527760537, 687995253, 896840060, 463398493, 604073952, 651509415, 849297920, 1107125354, 1443203081, 33038510, 36240361, 47233602, 61583963, 80267716, 7280674, 9491338, 5089936, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 32568011, 42453401, 55346940, 72137420, 94051424, 122587668, 159815386, 208325443, 228022966, 297250674, 3085121]
def R72 : List ℤ := [230791944956, 150427476813, 114258332578, 73942536280, 42591076098]
theorem st72 : stepV V71 = V72 := by decide +kernel
theorem ok72 : vals V72 = R72 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
def V73 : List ℤ := [3598634463, 126918746, 165443203, 88762444, 115695809, 150822242, 196612989, 256289758, 334109221, 435521299, 567746714, 739041578, 963360027, 1255875949, 583981602, 761282011, 992385048, 1293649677, 1686376168, 2198310128, 364692411, 475403674, 619707840, 807869353, 1053079407, 1372805933, 1789538724, 543811726, 708914937, 924108976, 56770749, 73988320, 1068409, 1392190, 1815606, 2365672, 3085121, 4020174, 5242224, 6832700, 8906884, 11611903, 15135774, 12898043, 16815556, 21915698, 28573816, 37243811, 48553385, 63292574, 82503511, 107561269, 140193810, 182776636, 238246907, 310575027, 404869781, 527760537, 687995253, 896840060, 1169110252, 604073952, 787449908, 849297920, 1107125354, 1443203081, 1881376627, 43073061, 47233602, 61583963, 80267716, 104644933, 9491338, 12370610, 6638172, 8650442, 11278847, 14701905, 19164576, 24984156, 32568011, 42453401, 55346940, 72137420, 94051424, 122587668, 159815386, 208325443, 271566398, 297250674, 387482170, 4020174]
def R73 : List ℤ := [300854953626, 196093970932, 148944459080, 96389613059, 55520881487]
theorem st73 : stepV V72 = V73 := by decide +kernel
theorem ok73 : vals V73 = R73 := by rw [fast_vals _ (by decide +kernel)]; decide +kernel
end OMA.S_oeis_a005150

-- Trace.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
def traceOK : List (List ℤ) → Vect → Prop
  | [], _ => True
  | r::rs, v => ws.map (fun w => weight w v) = r ∧ traceOK rs (trans v)

def rows74 : List (List ℤ) := []
theorem trace74 (v : Vect) : traceOK rows74 v := trivial
def rows73 := R73::rows74
theorem trace73 : traceOK rows73 (liftV V73) := by
  refine ⟨ok73, ?_⟩
  trivial
def rows72 := R72::rows73
theorem trace72 : traceOK rows72 (liftV V72) := by
  refine ⟨ok72, ?_⟩
  rw [← lift_step, st73]; exact trace73
def rows71 := R71::rows72
theorem trace71 : traceOK rows71 (liftV V71) := by
  refine ⟨ok71, ?_⟩
  rw [← lift_step, st72]; exact trace72
def rows70 := R70::rows71
theorem trace70 : traceOK rows70 (liftV V70) := by
  refine ⟨ok70, ?_⟩
  rw [← lift_step, st71]; exact trace71
def rows69 := R69::rows70
theorem trace69 : traceOK rows69 (liftV V69) := by
  refine ⟨ok69, ?_⟩
  rw [← lift_step, st70]; exact trace70
def rows68 := R68::rows69
theorem trace68 : traceOK rows68 (liftV V68) := by
  refine ⟨ok68, ?_⟩
  rw [← lift_step, st69]; exact trace69
def rows67 := R67::rows68
theorem trace67 : traceOK rows67 (liftV V67) := by
  refine ⟨ok67, ?_⟩
  rw [← lift_step, st68]; exact trace68
def rows66 := R66::rows67
theorem trace66 : traceOK rows66 (liftV V66) := by
  refine ⟨ok66, ?_⟩
  rw [← lift_step, st67]; exact trace67
def rows65 := R65::rows66
theorem trace65 : traceOK rows65 (liftV V65) := by
  refine ⟨ok65, ?_⟩
  rw [← lift_step, st66]; exact trace66
def rows64 := R64::rows65
theorem trace64 : traceOK rows64 (liftV V64) := by
  refine ⟨ok64, ?_⟩
  rw [← lift_step, st65]; exact trace65
def rows63 := R63::rows64
theorem trace63 : traceOK rows63 (liftV V63) := by
  refine ⟨ok63, ?_⟩
  rw [← lift_step, st64]; exact trace64
def rows62 := R62::rows63
theorem trace62 : traceOK rows62 (liftV V62) := by
  refine ⟨ok62, ?_⟩
  rw [← lift_step, st63]; exact trace63
def rows61 := R61::rows62
theorem trace61 : traceOK rows61 (liftV V61) := by
  refine ⟨ok61, ?_⟩
  rw [← lift_step, st62]; exact trace62
def rows60 := R60::rows61
theorem trace60 : traceOK rows60 (liftV V60) := by
  refine ⟨ok60, ?_⟩
  rw [← lift_step, st61]; exact trace61
def rows59 := R59::rows60
theorem trace59 : traceOK rows59 (liftV V59) := by
  refine ⟨ok59, ?_⟩
  rw [← lift_step, st60]; exact trace60
def rows58 := R58::rows59
theorem trace58 : traceOK rows58 (liftV V58) := by
  refine ⟨ok58, ?_⟩
  rw [← lift_step, st59]; exact trace59
def rows57 := R57::rows58
theorem trace57 : traceOK rows57 (liftV V57) := by
  refine ⟨ok57, ?_⟩
  rw [← lift_step, st58]; exact trace58
def rows56 := R56::rows57
theorem trace56 : traceOK rows56 (liftV V56) := by
  refine ⟨ok56, ?_⟩
  rw [← lift_step, st57]; exact trace57
def rows55 := R55::rows56
theorem trace55 : traceOK rows55 (liftV V55) := by
  refine ⟨ok55, ?_⟩
  rw [← lift_step, st56]; exact trace56
def rows54 := R54::rows55
theorem trace54 : traceOK rows54 (liftV V54) := by
  refine ⟨ok54, ?_⟩
  rw [← lift_step, st55]; exact trace55
def rows53 := R53::rows54
theorem trace53 : traceOK rows53 (liftV V53) := by
  refine ⟨ok53, ?_⟩
  rw [← lift_step, st54]; exact trace54
def rows52 := R52::rows53
theorem trace52 : traceOK rows52 (liftV V52) := by
  refine ⟨ok52, ?_⟩
  rw [← lift_step, st53]; exact trace53
def rows51 := R51::rows52
theorem trace51 : traceOK rows51 (liftV V51) := by
  refine ⟨ok51, ?_⟩
  rw [← lift_step, st52]; exact trace52
def rows50 := R50::rows51
theorem trace50 : traceOK rows50 (liftV V50) := by
  refine ⟨ok50, ?_⟩
  rw [← lift_step, st51]; exact trace51
def rows49 := R49::rows50
theorem trace49 : traceOK rows49 (liftV V49) := by
  refine ⟨ok49, ?_⟩
  rw [← lift_step, st50]; exact trace50
def rows48 := R48::rows49
theorem trace48 : traceOK rows48 (liftV V48) := by
  refine ⟨ok48, ?_⟩
  rw [← lift_step, st49]; exact trace49
def rows47 := R47::rows48
theorem trace47 : traceOK rows47 (liftV V47) := by
  refine ⟨ok47, ?_⟩
  rw [← lift_step, st48]; exact trace48
def rows46 := R46::rows47
theorem trace46 : traceOK rows46 (liftV V46) := by
  refine ⟨ok46, ?_⟩
  rw [← lift_step, st47]; exact trace47
def rows45 := R45::rows46
theorem trace45 : traceOK rows45 (liftV V45) := by
  refine ⟨ok45, ?_⟩
  rw [← lift_step, st46]; exact trace46
def rows44 := R44::rows45
theorem trace44 : traceOK rows44 (liftV V44) := by
  refine ⟨ok44, ?_⟩
  rw [← lift_step, st45]; exact trace45
def rows43 := R43::rows44
theorem trace43 : traceOK rows43 (liftV V43) := by
  refine ⟨ok43, ?_⟩
  rw [← lift_step, st44]; exact trace44
def rows42 := R42::rows43
theorem trace42 : traceOK rows42 (liftV V42) := by
  refine ⟨ok42, ?_⟩
  rw [← lift_step, st43]; exact trace43
def rows41 := R41::rows42
theorem trace41 : traceOK rows41 (liftV V41) := by
  refine ⟨ok41, ?_⟩
  rw [← lift_step, st42]; exact trace42
def rows40 := R40::rows41
theorem trace40 : traceOK rows40 (liftV V40) := by
  refine ⟨ok40, ?_⟩
  rw [← lift_step, st41]; exact trace41
def rows39 := R39::rows40
theorem trace39 : traceOK rows39 (liftV V39) := by
  refine ⟨ok39, ?_⟩
  rw [← lift_step, st40]; exact trace40
def rows38 := R38::rows39
theorem trace38 : traceOK rows38 (liftV V38) := by
  refine ⟨ok38, ?_⟩
  rw [← lift_step, st39]; exact trace39
def rows37 := R37::rows38
theorem trace37 : traceOK rows37 (liftV V37) := by
  refine ⟨ok37, ?_⟩
  rw [← lift_step, st38]; exact trace38
def rows36 := R36::rows37
theorem trace36 : traceOK rows36 (liftV V36) := by
  refine ⟨ok36, ?_⟩
  rw [← lift_step, st37]; exact trace37
def rows35 := R35::rows36
theorem trace35 : traceOK rows35 (liftV V35) := by
  refine ⟨ok35, ?_⟩
  rw [← lift_step, st36]; exact trace36
def rows34 := R34::rows35
theorem trace34 : traceOK rows34 (liftV V34) := by
  refine ⟨ok34, ?_⟩
  rw [← lift_step, st35]; exact trace35
def rows33 := R33::rows34
theorem trace33 : traceOK rows33 (liftV V33) := by
  refine ⟨ok33, ?_⟩
  rw [← lift_step, st34]; exact trace34
def rows32 := R32::rows33
theorem trace32 : traceOK rows32 (liftV V32) := by
  refine ⟨ok32, ?_⟩
  rw [← lift_step, st33]; exact trace33
def rows31 := R31::rows32
theorem trace31 : traceOK rows31 (liftV V31) := by
  refine ⟨ok31, ?_⟩
  rw [← lift_step, st32]; exact trace32
def rows30 := R30::rows31
theorem trace30 : traceOK rows30 (liftV V30) := by
  refine ⟨ok30, ?_⟩
  rw [← lift_step, st31]; exact trace31
def rows29 := R29::rows30
theorem trace29 : traceOK rows29 (liftV V29) := by
  refine ⟨ok29, ?_⟩
  rw [← lift_step, st30]; exact trace30
def rows28 := R28::rows29
theorem trace28 : traceOK rows28 (liftV V28) := by
  refine ⟨ok28, ?_⟩
  rw [← lift_step, st29]; exact trace29
def rows27 := R27::rows28
theorem trace27 : traceOK rows27 (liftV V27) := by
  refine ⟨ok27, ?_⟩
  rw [← lift_step, st28]; exact trace28
def rows26 := R26::rows27
theorem trace26 : traceOK rows26 (liftV V26) := by
  refine ⟨ok26, ?_⟩
  rw [← lift_step, st27]; exact trace27
def rows25 := R25::rows26
theorem trace25 : traceOK rows25 (liftV V25) := by
  refine ⟨ok25, ?_⟩
  rw [← lift_step, st26]; exact trace26
def rows24 := R24::rows25
theorem trace24 : traceOK rows24 (liftV V24) := by
  refine ⟨ok24, ?_⟩
  rw [← lift_step, st25]; exact trace25
def rows23 := R23::rows24
theorem trace23 : traceOK rows23 (liftV V23) := by
  refine ⟨ok23, ?_⟩
  rw [← lift_step, st24]; exact trace24
def rows22 := R22::rows23
theorem trace22 : traceOK rows22 (liftV V22) := by
  refine ⟨ok22, ?_⟩
  rw [← lift_step, st23]; exact trace23
def rows21 := R21::rows22
theorem trace21 : traceOK rows21 (liftV V21) := by
  refine ⟨ok21, ?_⟩
  rw [← lift_step, st22]; exact trace22
def rows20 := R20::rows21
theorem trace20 : traceOK rows20 (liftV V20) := by
  refine ⟨ok20, ?_⟩
  rw [← lift_step, st21]; exact trace21
def rows19 := R19::rows20
theorem trace19 : traceOK rows19 (liftV V19) := by
  refine ⟨ok19, ?_⟩
  rw [← lift_step, st20]; exact trace20
def rows18 := R18::rows19
theorem trace18 : traceOK rows18 (liftV V18) := by
  refine ⟨ok18, ?_⟩
  rw [← lift_step, st19]; exact trace19
def rows17 := R17::rows18
theorem trace17 : traceOK rows17 (liftV V17) := by
  refine ⟨ok17, ?_⟩
  rw [← lift_step, st18]; exact trace18
def rows16 := R16::rows17
theorem trace16 : traceOK rows16 (liftV V16) := by
  refine ⟨ok16, ?_⟩
  rw [← lift_step, st17]; exact trace17
def rows15 := R15::rows16
theorem trace15 : traceOK rows15 (liftV V15) := by
  refine ⟨ok15, ?_⟩
  rw [← lift_step, st16]; exact trace16
def rows14 := R14::rows15
theorem trace14 : traceOK rows14 (liftV V14) := by
  refine ⟨ok14, ?_⟩
  rw [← lift_step, st15]; exact trace15
def rows13 := R13::rows14
theorem trace13 : traceOK rows13 (liftV V13) := by
  refine ⟨ok13, ?_⟩
  rw [← lift_step, st14]; exact trace14
def rows12 := R12::rows13
theorem trace12 : traceOK rows12 (liftV V12) := by
  refine ⟨ok12, ?_⟩
  rw [← lift_step, st13]; exact trace13
def rows11 := R11::rows12
theorem trace11 : traceOK rows11 (liftV V11) := by
  refine ⟨ok11, ?_⟩
  rw [← lift_step, st12]; exact trace12
def rows10 := R10::rows11
theorem trace10 : traceOK rows10 (liftV V10) := by
  refine ⟨ok10, ?_⟩
  rw [← lift_step, st11]; exact trace11
def rows9 := R9::rows10
theorem trace9 : traceOK rows9 (liftV V9) := by
  refine ⟨ok9, ?_⟩
  rw [← lift_step, st10]; exact trace10
def rows8 := R8::rows9
theorem trace8 : traceOK rows8 (liftV V8) := by
  refine ⟨ok8, ?_⟩
  rw [← lift_step, st9]; exact trace9
def rows7 := R7::rows8
theorem trace7 : traceOK rows7 (liftV V7) := by
  refine ⟨ok7, ?_⟩
  rw [← lift_step, st8]; exact trace8
def rows6 := R6::rows7
theorem trace6 : traceOK rows6 (liftV V6) := by
  refine ⟨ok6, ?_⟩
  rw [← lift_step, st7]; exact trace7
def rows5 := R5::rows6
theorem trace5 : traceOK rows5 (liftV V5) := by
  refine ⟨ok5, ?_⟩
  rw [← lift_step, st6]; exact trace6
def rows4 := R4::rows5
theorem trace4 : traceOK rows4 (liftV V4) := by
  refine ⟨ok4, ?_⟩
  rw [← lift_step, st5]; exact trace5
def rows3 := R3::rows4
theorem trace3 : traceOK rows3 (liftV V3) := by
  refine ⟨ok3, ?_⟩
  rw [← lift_step, st4]; exact trace4
def rows2 := R2::rows3
theorem trace2 : traceOK rows2 (liftV V2) := by
  refine ⟨ok2, ?_⟩
  rw [← lift_step, st3]; exact trace3
def rows1 := R1::rows2
theorem trace1 : traceOK rows1 (liftV V1) := by
  refine ⟨ok1, ?_⟩
  rw [← lift_step, st2]; exact trace2
def rows0 := R0::rows1
theorem trace0 : traceOK rows0 (liftV V0) := by
  refine ⟨ok0, ?_⟩
  rw [← lift_step, st1]; exact trace1
end OMA.S_oeis_a005150

-- Project.lean
namespace OMA.S_oeis_a005150
def ig (r : RI) : List RI → RI
  | [] => pt 0
  | a::l => iadd a (imul r (ig r l))
def realG (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::l => a+x*realG x l
theorem ig_sound {r : RI} {x : ℝ} (hx : encl r x) {l : List RI} {v : List ℝ} (hv : List.Forall₂ encl l v) : encl (ig r l) (realG x v) := by
  induction hv with
  | nil => simpa [ig,realG] using encl_pt 0
  | cons ha _ ih => exact encl_add ha (encl_mul hx ih)
theorem dot_geom (x : ℝ) (v : List ℝ) (n : ℕ) : dotS (fun n => x^n) v n = realG x v * x^n := by
  induction v generalizing n with
  | nil => simp [dotS,realG]
  | cons a l ih => simp only [dotS,realG,ih,pow_succ]; ring
theorem den_box {x : ℝ} (hx : encl box x) : encl (ig box QT.tail) (denomQ x coeff73) := by
  unfold denomQ; rw [← dotQ, dot_geom]; simpa using ig_sound hx (q_encl hx)
def entry (r : List ℤ) (j : ℕ) : ℤ := r[j]?.getD 0
def isum (j : ℕ) : List RI → List (List ℤ) → RI
  | a::l,r::rs => iadd (imul a (pt (entry r j))) (isum j l rs)
  | _,_ => pt 0
def moving (w : ℕ → ℤ) (v : Vect) (n : ℕ) : ℝ := weight w ((trans^n) v)
theorem dot_shift (w : ℕ → ℤ) (v : Vect) (l : List ℝ) (n : ℕ) : dotS (moving w (trans v)) l n = dotS (moving w v) l (n+1) := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => rw [dotS,dotS,ih]; simp [moving,pow_succ,Module.End.mul_apply]
theorem project_samples {j : ℕ} {w : ℕ → ℤ} (hw : ws[j]? = some w) {l : List RI} {p : List ℝ} (hl : List.Forall₂ encl l p) (rs : List (List ℤ)) (v : Vect) (ht : traceOK rs v) (hn : rs.length = l.length) : encl (isum j l rs) (dotS (moving w v) p 0) := by
  induction hl generalizing rs v with
  | nil => cases rs <;> simpa [isum,dotS] using encl_pt 0
  | @cons a b l p ha _ ih =>
    cases rs with
    | nil => simp at hn
    | cons r rs =>
      obtain ⟨he,hh⟩ := ht
      have hv : entry r j = weight w v := by rw [entry, ← he, List.getElem?_map, hw]; rfl
      have hs : dotS (moving w (trans v)) p 0 = dotS (moving w v) p 1 := by
        -- shifting is proved by induction on coefficient list below
        apply dot_shift
      rw [isum,dotS, ← hs]
      apply encl_add _ (ih rs _ hh (by simpa using hn))
      have he' := encl_mul ha (encl_pt (entry r j : ℚ)); simpa [moving,hv] using he'

end OMA.S_oeis_a005150

-- Amplitudes.lean
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
def dbox : RI := (96337436,96337437)
theorem d_ok : inside (ig box QT.tail) dbox = true := by decide +kernel
theorem d_encl {x : ℝ} (hx : encl box x) : encl dbox (denomQ x coeff73) := widen (den_box hx) d_ok
def invD : RI := (1/dbox.2,1/dbox.1)
theorem inv_sound {x : ℝ} (hx : encl box x) : encl invD (denomQ x coeff73)⁻¹ := by
  obtain ⟨h1,h2⟩ := d_encl hx
  have hp : (0:ℝ) < (dbox.1:ℝ) := by norm_num [dbox]
  have hq := hp.trans_le h1
  simpa [encl,invD,one_div] using And.intro (inv_anti₀ hq h2) (inv_anti₀ hp h1)
abbrev signal (w : ℕ → ℤ) := moving w (liftV startV)
noncomputable abbrev A (x : ℝ) (w : ℕ → ℤ) := amplitude x coeff73 (signal w)
theorem A_box {x : ℝ} (hx : encl box x) {j : ℕ} {w : ℕ → ℤ} (hj : ws[j]? = some w) : encl (imul (isum j QT.tail rows0) invD) (A x w) := by
  have H := project_samples hj (q_encl hx) rows0 _ trace0 (by decide +kernel)
  rw [dotQ] at H
  simpa [A,amplitude,signal,div_eq_mul_inv,V0] using encl_mul H (inv_sound hx)
def ab0 : RI := (1184056/1000,1184057/1000)
theorem ac0 : inside (imul (isum 0 QT.tail rows0) invD) ab0 = true := by decide +kernel
theorem amplitude0 {x : ℝ} (hx : encl box x) : encl ab0 (A x (digitsL)) := widen (A_box hx (j:=0) rfl) ac0
def ab1 : RI := (771754/1000,771755/1000)
theorem ac1 : inside (imul (isum 1 QT.tail rows0) invD) ab1 = true := by decide +kernel
theorem amplitude1 {x : ℝ} (hx : encl box x) : encl ab1 (A x (digitsD)) := widen (A_box hx (j:=1) rfl) ac1
def ab2 : RI := (586191/1000,586192/1000)
theorem ac2 : inside (imul (isum 2 QT.tail rows0) invD) ab2 = true := by decide +kernel
theorem amplitude2 {x : ℝ} (hx : encl box x) : encl ab2 (A x (digitsC 1)) := widen (A_box hx (j:=2) rfl) ac2
def ab3 : RI := (379354/1000,379356/1000)
theorem ac3 : inside (imul (isum 3 QT.tail rows0) invD) ab3 = true := by decide +kernel
theorem amplitude3 {x : ℝ} (hx : encl box x) : encl ab3 (A x (digitsC 2)) := widen (A_box hx (j:=3) rfl) ac3
def ab4 : RI := (218509/1000,218510/1000)
theorem ac4 : inside (imul (isum 4 QT.tail rows0) invD) ab4 = true := by decide +kernel
theorem amplitude4 {x : ℝ} (hx : encl box x) : encl ab4 (A x (digitsC 3)) := widen (A_box hx (j:=4) rfl) ac4

end OMA.S_oeis_a005150

-- Limits.lean
namespace OMA.S_oeis_a005150
open Filter
open scoped Topology
noncomputable abbrev K (x : ℝ) := A x digitsD / x^25
noncomputable abbrev Lval (x : ℝ) := (A x (digitsC 2) + A x (digitsC 3) - A x (digitsC 1)) / (A x (digitsC 1) + A x (digitsC 2) + A x (digitsC 3))
theorem xpos {x : ℝ} (hx : encl box x) : 1 < x := lt_of_lt_of_le (by norm_num [box,lb] : (1:ℝ)<(box.1:ℝ)) hx.1
theorem sigconv {x : ℝ} (hx : encl box x) (hp : heval x coeff73=0) (w : ℕ → ℤ) : Tendsto (fun n => signal w n / x^n) atTop (𝓝 (A x w)) := by
  apply conv x hx hp
  · exact ne_of_gt (lt_of_lt_of_le (by norm_num [dbox] : (0:ℝ)<(dbox.1:ℝ)) (d_encl hx).1)
  · intro n; change evalS (fun i => (obs (weight w) startV i : ℝ)) coeff73 n = 0; rw [cast_evalS,scalar_recurrence]; norm_num
theorem bounds_final {x : ℝ} (hx : encl box x) : 1.021 ≤ K x ∧ K x < 1.022 ∧ 0.005 ≤ Lval x ∧ Lval x < 0.015 := by
  have hD := amplitude1 hx; have h1 := amplitude2 hx; have h2 := amplitude3 hx; have h3 := amplitude4 hx
  norm_num [encl, ab1, ab2, ab3, ab4] at hD h1 h2 h3
  have hxp : 0<x := (xpos hx).le.trans_lt' zero_lt_one
  have lo : (755821/1000:ℝ) ≤ x^25 := by
    apply le_trans _ (pow_le_pow_left₀ (a:=(box.1:ℝ)) (by norm_num [box,lb]) hx.1 25)
    change (755821/1000:ℝ) ≤ (box.1:ℝ)^25
    norm_num [box,lb,ub]
  have hi : x^25 ≤ (755823/1000:ℝ) := by
    apply le_trans (pow_le_pow_left₀ hxp.le hx.2 25) _
    change (box.2:ℝ)^25 ≤ (755823/1000:ℝ)
    norm_num [box,lb,ub]
  have hS : 0 < A x (digitsC 1) + A x (digitsC 2) + A x (digitsC 3) := by linarith
  unfold K Lval; rw [le_div_iff₀ (pow_pos hxp 25),div_lt_iff₀ (pow_pos hxp 25),le_div_iff₀ hS,div_lt_iff₀ hS]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end OMA.S_oeis_a005150

-- Solution.lean
namespace OMA.S_oeis_a005150
open Filter
open scoped Topology
theorem solved :
    ∃ lam k L : ℝ,
      Filter.Tendsto (fun n : ℕ => (len (a (n + 1)) : ℝ) / (len (a n) : ℝ))
        Filter.atTop (nhds lam) ∧
      (1.021 : ℝ) ≤ k ∧ k < (1.022 : ℝ) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (DC (a n) : ℝ)) (fun n : ℕ => k * lam ^ n) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          ((c 2 (a n) : ℝ) + (c 3 (a n) : ℝ) - (c 1 (a n) : ℝ)) /
            ((c 1 (a n) : ℝ) + (c 2 (a n) : ℝ) + (c 3 (a n) : ℝ)))
        Filter.atTop (nhds L) ∧
      (0.005 : ℝ) ≤ L ∧ L < (0.015 : ℝ) := by
  obtain ⟨x,hx,hp⟩ := root_exists
  have hb : encl box x := hx
  have hx1 := xpos hb; have hx0 : 0 < x := by linarith
  obtain ⟨hk,hk',hL,hL'⟩ := bounds_final hb
  have hl0 : A x digitsL ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [ab0] : (0:ℝ)<(ab0.1:ℝ)) (amplitude0 hb).1)
  have hd0 : A x digitsD ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [ab1] : (0:ℝ)<(ab1.1:ℝ)) (amplitude1 hb).1)
  have hlen (n : ℕ) : signal digitsL n = (len (a (n+25)) : ℝ) := by
    change (obs (weight digitsL) startV n : ℝ) = _; rw [len_obs,Nat.add_comm 25 n]; norm_cast
  have hdc (n : ℕ) : signal digitsD n = (DC (a (n+25)) : ℝ)+1 := by
    change (obs (weight digitsD) startV n : ℝ) = _; rw [dc_obs,Nat.add_comm 25 n]; norm_cast
  have hc (d n : ℕ) : signal (digitsC d) n = (c d (a (n+25)) : ℝ) := by
    change (obs (weight (digitsC d)) startV n : ℝ) = _; rw [c_obs,Nat.add_comm 25 n]; norm_cast
  refine ⟨x,K x,Lval x,?_,hk,hk',?_,?_,hL,hL'⟩
  · apply (tendsto_add_atTop_iff_nat 25).mp
    have h := sigconv hb hp digitsL
    have H := (((tendsto_add_atTop_iff_nat 1).mpr h).div h hl0).mul_const x
    rw [div_self hl0,one_mul] at H
    apply H.congr; intro n
    simp only [Pi.div_apply,hlen,Nat.add_right_comm n 1 25,pow_succ]
    field_simp
  · apply Asymptotics.isEquivalent_of_tendsto_one; apply (tendsto_add_atTop_iff_nat 25).mp
    have hi := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hx0.le) (inv_lt_one_of_one_lt₀ hx1)
    have H := ((sigconv hb hp digitsD).sub hi).div_const (A x digitsD)
    rw [sub_zero,div_self hd0] at H
    apply H.congr; intro n
    simp only [Pi.sub_apply, Pi.div_apply, hdc, K, pow_add, inv_pow]; field_simp; ring
  · apply (tendsto_add_atTop_iff_nat 25).mp
    have h1 := sigconv hb hp (digitsC 1); have h2 := sigconv hb hp (digitsC 2); have h3 := sigconv hb hp (digitsC 3)
    have ha := (amplitude2 hb).1; have hbb := (amplitude3 hb).1; have hcc := (amplitude4 hb).1
    norm_num [ab2,ab3,ab4] at ha hbb hcc
    have H := ((h2.add h3).sub h1).div ((h1.add h2).add h3) (by linarith)
    apply H.congr; intro n
    simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply,hc, ← add_div, ← sub_div]
    field_simp

end OMA.S_oeis_a005150

theorem OMA.solution : type_of% @OMA.S_oeis_a005150.main := OMA.S_oeis_a005150.solved
