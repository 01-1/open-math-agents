import OMAReductions.R_oeis_a236968_R1
import Mathlib

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a236968_R1.H1 := by
  intro n h1 hn
  interval_cases n
  · exact ⟨1, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨3, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨3, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨5, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨5, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨1, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨10, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨7, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨7, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨7, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨18, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨1, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨17, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨17, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨7, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨17, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨3, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨7, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨7, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨25, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨30, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨25, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨25, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨3, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨25, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨33, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨25, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨5, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨40, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨33, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨33, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨25, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨23, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨45, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨45, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨23, 27, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 27 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨45, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨25, 27, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 27 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨52, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨47, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨33, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨33, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨58, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨45, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨33, 30, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 30 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨7, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨47, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨33, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨25, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨45, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨45, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨7, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨70, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨1, 75, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 75 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨45, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨3, 75, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 75 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨45, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨77, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨77, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨47, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨77, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨77, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨45, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨77, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨17, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨33, 55, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 55 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨47, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨87, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨87, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨47, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨87, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨1, 93, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 93 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨77, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨47, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨47, 50, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 50 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨95, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨95, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨23, 77, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 77 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨100, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨100, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨87, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨77, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨25, 81, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 81 = 54 by decide +kernel]; norm_num⟩
  · exact ⟨23, 84, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 84 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨103, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨95, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨107, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨107, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨103, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨107, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨107, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨103, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨107, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨103, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨33, 85, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 85 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨95, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨87, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨107, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨95, 27, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 27 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨95, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨47, 77, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 77 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨107, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨7, 119, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 119 = 96 by decide +kernel]; norm_num⟩
  · exact ⟨87, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨87, 41, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨77, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨45, 85, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 85 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨95, 36, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 36 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨103, 29, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨95, 38, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 38 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨77, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨87, 48, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 48 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨25, 111, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 111 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨95, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨135, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨138, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨138, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨107, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨137, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨95, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨135, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨107, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨135, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨103, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨95, 54, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 54 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨147, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨147, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨147, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨147, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨77, 77, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 77 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨147, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨107, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨147, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨147, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨147, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨103, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨143, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨137, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨143, 20, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 20 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨147, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨137, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨103, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨143, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨137, 31, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨147, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨137, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨107, 64, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 64 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨147, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨172, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨172, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨135, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨143, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨107, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨143, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨147, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨177, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨177, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨177, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨177, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨175, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨177, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨137, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨177, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨143, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨177, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨95, 95, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 95 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨147, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨175, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨192, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨192, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨147, 48, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 48 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨103, 93, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 93 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨147, 50, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 50 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨175, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨143, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨177, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨77, 124, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 124 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨177, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨137, 66, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 66 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨135, 69, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 69 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨143, 62, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 62 = 30 by decide +kernel]; norm_num⟩
  · exact ⟨143, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨175, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨143, 65, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 65 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨177, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨177, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨177, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨205, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨175, 38, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 38 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨205, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨175, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨147, 69, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 69 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨177, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨137, 81, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 81 = 54 by decide +kernel]; norm_num⟩
  · exact ⟨205, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨175, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨177, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨135, 87, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 87 = 56 by decide +kernel]; norm_num⟩
  · exact ⟨205, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨217, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨177, 48, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 48 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨217, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨177, 50, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 50 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨217, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨175, 54, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 54 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨217, 13, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨217, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨205, 27, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 27 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨143, 90, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 90 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨217, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨217, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨215, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨177, 60, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 60 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨217, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨238, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨238, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨215, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨213, 29, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨217, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨205, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨217, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨213, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨213, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨143, 105, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 105 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨217, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨215, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨217, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨247, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨217, 36, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 36 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨215, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨247, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨217, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨247, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨247, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨247, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨215, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨213, 48, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 48 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨217, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨217, 46, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 46 = 22 by decide +kernel]; norm_num⟩
  · exact ⟨247, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨217, 48, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 48 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨143, 123, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 123 = 80 by decide +kernel]; norm_num⟩
  · exact ⟨215, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨205, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨268, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨268, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨270, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨270, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨217, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨103, 171, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 171 = 108 by decide +kernel]; norm_num⟩
  · exact ⟨205, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨143, 133, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 133 = 108 by decide +kernel]; norm_num⟩
  · exact ⟨217, 60, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 60 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨247, 31, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨247, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨215, 65, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 65 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨247, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨215, 67, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨205, 78, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 78 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨247, 37, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨215, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨247, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨247, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨147, 141, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 141 = 92 by decide +kernel]; norm_num⟩
  · exact ⟨217, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨205, 85, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 85 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨215, 76, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 76 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨247, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨247, 46, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 46 = 22 by decide +kernel]; norm_num⟩
  · exact ⟨287, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨247, 48, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 48 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨287, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨107, 190, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 190 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨217, 81, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 81 = 54 by decide +kernel]; norm_num⟩
  · exact ⟨247, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨213, 87, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 87 = 56 by decide +kernel]; norm_num⟩
  · exact ⟨287, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨217, 85, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 85 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨247, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨247, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨287, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨147, 159, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 159 = 104 by decide +kernel]; norm_num⟩
  · exact ⟨247, 60, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 60 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨247, 61, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨247, 62, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 62 = 30 by decide +kernel]; norm_num⟩
  · exact ⟨247, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨217, 94, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 94 = 46 by decide +kernel]; norm_num⟩
  · exact ⟨283, 29, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨312, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨312, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨175, 140, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 140 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨217, 99, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 99 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨247, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨313, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨247, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨287, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨313, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨287, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨313, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨247, 77, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 77 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨313, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨287, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨217, 110, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 110 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨283, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨215, 114, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 114 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨1, 329, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 329 = 276 by decide +kernel]; norm_num⟩
  · exact ⟨287, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨325, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨205, 128, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 128 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨325, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨283, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨217, 119, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 119 = 96 by decide +kernel]; norm_num⟩
  · exact ⟨287, 50, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 50 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨333, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨325, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨313, 27, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 27 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨333, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨217, 125, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 125 = 100 by decide +kernel]; norm_num⟩
  · exact ⟨333, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨175, 169, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 169 = 156 by decide +kernel]; norm_num⟩
  · exact ⟨333, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨325, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨177, 170, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 170 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨325, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨348, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨348, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨313, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨352, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨352, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨347, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨287, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨333, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨287, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨357, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨357, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨137, 225, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 225 = 120 by decide +kernel]; norm_num⟩
  · exact ⟨357, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨325, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨355, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨333, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨355, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨357, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨313, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨325, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨325, 46, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 46 = 22 by decide +kernel]; norm_num⟩
  · exact ⟨347, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨347, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨357, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨347, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨355, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨333, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨287, 91, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 91 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨378, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨378, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨355, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨373, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨355, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨373, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨313, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨287, 99, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 99 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨373, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨333, 55, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 55 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨357, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨385, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨373, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨247, 145, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 145 = 112 by decide +kernel]; norm_num⟩
  · exact ⟨385, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨355, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨385, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨347, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨385, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨385, 13, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨333, 66, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 66 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨355, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨313, 88, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 88 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨397, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨357, 46, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 46 = 22 by decide +kernel]; norm_num⟩
  · exact ⟨355, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨397, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨385, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨397, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨373, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨397, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨397, 13, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨385, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨373, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨385, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨7, 407, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 407 = 360 by decide +kernel]; norm_num⟩
  · exact ⟨347, 68, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 68 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨325, 91, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 91 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨385, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨397, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨385, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨397, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨385, 36, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 36 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨385, 37, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨397, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨385, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨397, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨357, 69, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 69 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨385, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨347, 81, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 81 = 54 by decide +kernel]; norm_num⟩
  · exact ⟨373, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨385, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨373, 58, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 58 = 28 by decide +kernel]; norm_num⟩
  · exact ⟨425, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨432, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨432, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 122, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 122 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨397, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨385, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨373, 65, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 65 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨425, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨397, 43, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨425, 16, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 16 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨397, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨425, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨425, 19, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨425, 20, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 20 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨397, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨373, 74, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 74 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨385, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨448, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨448, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 78, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 78 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨443, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨397, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨397, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨425, 30, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 30 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨313, 143, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 143 = 120 by decide +kernel]; norm_num⟩
  · exact ⟨443, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨455, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨455, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨425, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨455, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨455, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨425, 38, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 38 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨397, 67, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨333, 132, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 132 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨385, 81, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 81 = 54 by decide +kernel]; norm_num⟩
  · exact ⟨397, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨465, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨465, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨455, 15, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 15 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨465, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨373, 99, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 99 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨455, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨425, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨455, 20, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 20 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨455, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨425, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨443, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨455, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨467, 13, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨455, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨443, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨455, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨355, 129, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 129 = 84 by decide +kernel]; norm_num⟩
  · exact ⟨455, 30, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 30 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨325, 161, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 161 = 132 by decide +kernel]; norm_num⟩
  · exact ⟨443, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨465, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨425, 64, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 64 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨455, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨455, 36, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 36 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨455, 37, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨467, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨455, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨467, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨397, 99, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 99 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨455, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨357, 141, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 141 = 92 by decide +kernel]; norm_num⟩
  · exact ⟨443, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨495, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨425, 76, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 76 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨467, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨495, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨467, 37, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨495, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨467, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨495, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨443, 65, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 65 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨467, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨467, 43, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨495, 16, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 16 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨467, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨443, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨325, 189, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 189 = 108 by decide +kernel]; norm_num⟩
  · exact ⟨495, 20, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 20 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨467, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨467, 50, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 50 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨467, 51, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 51 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨495, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨455, 65, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 65 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨520, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨520, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨495, 29, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨495, 30, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 30 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨355, 171, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 171 = 108 by decide +kernel]; norm_num⟩
  · exact ⟨455, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨143, 385, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 385 = 240 by decide +kernel]; norm_num⟩
  · exact ⟨455, 74, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 74 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨467, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨467, 64, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 64 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨347, 185, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 185 = 144 by decide +kernel]; norm_num⟩
  · exact ⟨467, 66, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 66 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨465, 69, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 69 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨467, 68, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 68 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨455, 81, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 81 = 54 by decide +kernel]; norm_num⟩
  · exact ⟨467, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨313, 225, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 225 = 120 by decide +kernel]; norm_num⟩
  · exact ⟨467, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨355, 185, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 185 = 144 by decide +kernel]; norm_num⟩
  · exact ⟨467, 74, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 74 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨495, 47, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨467, 76, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 76 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨425, 119, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 119 = 96 by decide +kernel]; norm_num⟩
  · exact ⟨467, 78, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 78 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨287, 259, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 259 = 216 by decide +kernel]; norm_num⟩
  · exact ⟨467, 80, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 80 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨543, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨357, 192, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 192 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨217, 333, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 333 = 216 by decide +kernel]; norm_num⟩
  · exact ⟨543, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨465, 87, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 87 = 56 by decide +kernel]; norm_num⟩
  · exact ⟨543, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨467, 87, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 87 = 56 by decide +kernel]; norm_num⟩
  · exact ⟨543, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨355, 201, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 201 = 132 by decide +kernel]; norm_num⟩
  · exact ⟨467, 90, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 90 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨555, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨555, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨455, 105, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 105 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨555, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨355, 207, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 207 = 132 by decide +kernel]; norm_num⟩
  · exact ⟨562, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨562, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 98, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 98 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨443, 123, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 123 = 80 by decide +kernel]; norm_num⟩
  · exact ⟨455, 112, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 112 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨543, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨467, 102, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 102 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨565, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨555, 16, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 16 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨565, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨565, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨565, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨565, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨543, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨565, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨565, 13, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨565, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨283, 297, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 297 = 180 by decide +kernel]; norm_num⟩
  · exact ⟨467, 114, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 114 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨397, 185, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 185 = 144 by decide +kernel]; norm_num⟩
  · exact ⟨565, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨397, 187, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 187 = 160 by decide +kernel]; norm_num⟩
  · exact ⟨555, 30, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 30 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨565, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨555, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨577, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨555, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨467, 123, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 123 = 80 by decide +kernel]; norm_num⟩
  · exact ⟨565, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨357, 235, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 235 = 184 by decide +kernel]; norm_num⟩
  · exact ⟨565, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨577, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨555, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨455, 141, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 141 = 92 by decide +kernel]; norm_num⟩
  · exact ⟨443, 154, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 154 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨443, 155, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 155 = 120 by decide +kernel]; norm_num⟩
  · exact ⟨577, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨597, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨597, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨597, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨597, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨247, 357, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 357 = 192 by decide +kernel]; norm_num⟩
  · exact ⟨597, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨555, 51, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 51 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨597, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨597, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨597, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨467, 143, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 143 = 120 by decide +kernel]; norm_num⟩
  · exact ⟨593, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨577, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨612, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨612, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨555, 60, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 60 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨577, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨593, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨577, 41, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨597, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨597, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨425, 196, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 196 = 84 by decide +kernel]; norm_num⟩
  · exact ⟨597, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨593, 30, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 30 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨555, 69, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 69 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨577, 48, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 48 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨593, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨373, 254, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 254 = 126 by decide +kernel]; norm_num⟩
  · exact ⟨593, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨597, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨597, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨597, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨565, 67, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨577, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨577, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨555, 80, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 80 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨495, 141, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 141 = 92 by decide +kernel]; norm_num⟩
  · exact ⟨597, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨593, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨577, 62, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 62 = 30 by decide +kernel]; norm_num⟩
  · exact ⟨577, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨597, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨637, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨642, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨642, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨637, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨637, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨637, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨637, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨637, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨467, 183, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 183 = 120 by decide +kernel]; norm_num⟩
  · exact ⟨637, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨577, 75, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 75 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨577, 76, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 76 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨637, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨637, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨455, 201, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 201 = 132 by decide +kernel]; norm_num⟩
  · exact ⟨597, 60, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 60 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨593, 65, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 65 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨637, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨655, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨577, 84, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 84 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨655, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨655, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨655, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨655, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨597, 69, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 69 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨655, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨653, 15, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 15 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨655, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨593, 77, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 77 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨653, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨637, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨655, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨667, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨577, 98, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 98 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨667, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨653, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨675, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨675, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨565, 115, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 115 = 88 by decide +kernel]; norm_num⟩
  · exact ⟨675, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨655, 27, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 27 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨682, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨682, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨667, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨653, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨577, 110, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 110 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨653, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨667, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨675, 15, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 15 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨675, 16, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 16 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨675, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨655, 38, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 38 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨637, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨675, 20, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 20 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨577, 119, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 119 = 96 by decide +kernel]; norm_num⟩
  · exact ⟨653, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨653, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨675, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨637, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨667, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨655, 47, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨653, 50, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 50 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨455, 249, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 249 = 164 by decide +kernel]; norm_num⟩
  · exact ⟨675, 30, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 30 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨667, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨675, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨693, 15, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 15 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨693, 16, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 16 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨707, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨707, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨703, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨707, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨555, 159, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 159 = 104 by decide +kernel]; norm_num⟩
  · exact ⟨705, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨667, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨705, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨655, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨667, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨707, 13, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨703, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨637, 85, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 85 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨693, 30, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 30 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨577, 147, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 147 = 84 by decide +kernel]; norm_num⟩
  · exact ⟨693, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨593, 133, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 133 = 108 by decide +kernel]; norm_num⟩
  · exact ⟨693, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨723, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨655, 74, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 74 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨577, 153, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 153 = 96 by decide +kernel]; norm_num⟩
  · exact ⟨723, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨707, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨723, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨723, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨723, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨655, 81, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 81 = 54 by decide +kernel]; norm_num⟩
  · exact ⟨703, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨703, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨667, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨737, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨737, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨703, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨737, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨737, 7, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨723, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨737, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨637, 110, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 110 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨723, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨707, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨655, 95, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 95 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨737, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨747, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨693, 60, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 60 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨637, 117, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 117 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨747, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨723, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨747, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨753, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨747, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨703, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨753, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨703, 59, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨753, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨707, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨753, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨703, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨723, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨753, 15, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 15 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨753, 16, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 16 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨753, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨723, 48, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 48 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨737, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨753, 20, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 20 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨737, 37, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨707, 68, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 68 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨737, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨753, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨753, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨703, 76, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 76 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨637, 143, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 143 = 120 by decide +kernel]; norm_num⟩
  · exact ⟨737, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨737, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨753, 30, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 30 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨703, 81, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 81 = 54 by decide +kernel]; norm_num⟩
  · exact ⟨753, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨753, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨753, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨775, 13, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨737, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨705, 85, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 85 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨703, 88, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 88 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨705, 87, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 87 = 56 by decide +kernel]; norm_num⟩
  · exact ⟨753, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨737, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨565, 230, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 230 = 88 by decide +kernel]; norm_num⟩
  · exact ⟨775, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨753, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨787, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨707, 92, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 92 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨737, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨775, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨747, 55, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 55 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨775, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨555, 249, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 249 = 164 by decide +kernel]; norm_num⟩
  · exact ⟨737, 68, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 68 = 32 by decide +kernel]; norm_num⟩
  · exact ⟨593, 213, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 213 = 140 by decide +kernel]; norm_num⟩
  · exact ⟨737, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨773, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨787, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨787, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨775, 36, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 36 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨775, 37, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨753, 60, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 60 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨737, 77, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 77 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨737, 78, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 78 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨693, 123, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 123 = 80 by decide +kernel]; norm_num⟩
  · exact ⟨775, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨773, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨753, 66, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 66 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨675, 145, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 145 = 112 by decide +kernel]; norm_num⟩
  · exact ⟨775, 46, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 46 = 22 by decide +kernel]; norm_num⟩
  · exact ⟨775, 47, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨822, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨822, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨787, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨737, 90, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 90 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨787, 41, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨828, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨828, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨637, 194, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 194 = 96 by decide +kernel]; norm_num⟩
  · exact ⟨787, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨787, 46, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 46 = 22 by decide +kernel]; norm_num⟩
  · exact ⟨495, 339, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 339 = 224 by decide +kernel]; norm_num⟩
  · exact ⟨747, 88, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 88 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨787, 49, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 49 = 42 by decide +kernel]; norm_num⟩
  · exact ⟨703, 134, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 134 = 66 by decide +kernel]; norm_num⟩
  · exact ⟨775, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨787, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨837, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨837, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨787, 55, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 55 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨837, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨787, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨835, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨705, 141, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 141 = 92 by decide +kernel]; norm_num⟩
  · exact ⟨835, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨737, 111, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 111 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨775, 74, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 74 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨787, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨775, 76, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 76 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨693, 159, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 159 = 104 by decide +kernel]; norm_num⟩
  · exact ⟨703, 150, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 150 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨837, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨565, 290, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 290 = 112 by decide +kernel]; norm_num⟩
  · exact ⟨775, 81, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 81 = 54 by decide +kernel]; norm_num⟩
  · exact ⟨787, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨835, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨787, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨837, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨787, 74, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 74 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨837, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨787, 76, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 76 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨835, 29, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨787, 78, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 78 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨737, 129, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 129 = 84 by decide +kernel]; norm_num⟩
  · exact ⟨675, 192, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 192 = 64 by decide +kernel]; norm_num⟩
  · exact ⟨747, 121, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 121 = 110 by decide +kernel]; norm_num⟩
  · exact ⟨837, 32, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 32 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨837, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨837, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨737, 135, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 135 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨835, 38, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 38 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨835, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨787, 88, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 88 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨707, 169, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 169 = 156 by decide +kernel]; norm_num⟩
  · exact ⟨837, 40, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 40 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨837, 41, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨775, 104, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 104 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨835, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨880, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨880, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨837, 46, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 46 = 22 by decide +kernel]; norm_num⟩
  · exact ⟨837, 47, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨837, 48, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 48 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨703, 183, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 183 = 120 by decide +kernel]; norm_num⟩
  · exact ⟨837, 50, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 50 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨835, 53, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨835, 54, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 54 = 18 by decide +kernel]; norm_num⟩
  · exact ⟨775, 115, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 115 = 88 by decide +kernel]; norm_num⟩
  · exact ⟨835, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨837, 55, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 55 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨835, 58, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 58 = 28 by decide +kernel]; norm_num⟩
  · exact ⟨773, 121, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 121 = 110 by decide +kernel]; norm_num⟩
  · exact ⟨787, 108, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 108 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨773, 123, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 123 = 80 by decide +kernel]; norm_num⟩
  · exact ⟨837, 60, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 60 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨787, 111, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 111 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨773, 126, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 126 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨835, 65, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 65 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨787, 114, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 114 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨773, 129, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 129 = 84 by decide +kernel]; norm_num⟩
  · exact ⟨837, 66, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 66 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨787, 117, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 117 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨835, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨837, 69, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 69 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨835, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨903, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨737, 172, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 172 = 84 by decide +kernel]; norm_num⟩
  · exact ⟨723, 187, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 187 = 160 by decide +kernel]; norm_num⟩
  · exact ⟨903, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨907, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨903, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨737, 177, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 177 = 116 by decide +kernel]; norm_num⟩
  · exact ⟨907, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨707, 209, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 209 = 180 by decide +kernel]; norm_num⟩
  · exact ⟨907, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨903, 15, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 15 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨907, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨917, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨917, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨913, 9, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 9 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨917, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨747, 177, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 177 = 116 by decide +kernel]; norm_num⟩
  · exact ⟨837, 88, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 88 = 40 by decide +kernel]; norm_num⟩
  · exact ⟨835, 91, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 91 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨913, 14, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 14 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨907, 21, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 21 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨837, 92, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 92 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨917, 13, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨913, 18, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 18 = 6 by decide +kernel]; norm_num⟩
  · exact ⟨773, 159, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 159 = 104 by decide +kernel]; norm_num⟩
  · exact ⟨907, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨747, 187, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 187 = 160 by decide +kernel]; norm_num⟩
  · exact ⟨907, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨775, 161, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 161 = 132 by decide +kernel]; norm_num⟩
  · exact ⟨903, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨907, 31, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨835, 104, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 104 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨835, 105, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 105 = 48 by decide +kernel]; norm_num⟩
  · exact ⟨940, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨940, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨917, 26, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 26 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨773, 171, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 171 = 108 by decide +kernel]; norm_num⟩
  · exact ⟨917, 28, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 28 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨835, 111, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 111 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨913, 34, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 34 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨943, 5, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨907, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨917, 33, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 33 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨943, 8, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 8 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨917, 35, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 35 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨943, 10, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 10 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨943, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨943, 12, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num⟩
  · exact ⟨917, 39, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 39 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨703, 254, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 254 = 126 by decide +kernel]; norm_num⟩
  · exact ⟨913, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨917, 42, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 42 = 12 by decide +kernel]; norm_num⟩
  · exact ⟨775, 185, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 185 = 144 by decide +kernel]; norm_num⟩
  · exact ⟨917, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨917, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨903, 60, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 60 = 16 by decide +kernel]; norm_num⟩
  · exact ⟨835, 129, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 129 = 84 by decide +kernel]; norm_num⟩
  · exact ⟨943, 22, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 22 = 10 by decide +kernel]; norm_num⟩
  · exact ⟨555, 411, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 411 = 272 by decide +kernel]; norm_num⟩
  · exact ⟨917, 50, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 50 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨957, 11, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨917, 52, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 52 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨835, 135, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 135 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨913, 58, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 58 = 28 by decide +kernel]; norm_num⟩
  · exact ⟨943, 29, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨917, 56, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 56 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨917, 57, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 57 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨837, 138, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 138 = 44 by decide +kernel]; norm_num⟩
  · exact ⟨775, 201, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 201 = 132 by decide +kernel]; norm_num⟩
  · exact ⟨787, 190, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 190 = 72 by decide +kernel]; norm_num⟩
  · exact ⟨975, 3, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨975, 4, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 4 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨917, 63, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 63 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨975, 6, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 6 = 2 by decide +kernel]; norm_num⟩
  · exact ⟨957, 25, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 25 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨917, 66, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 66 = 20 by decide +kernel]; norm_num⟩
  · exact ⟨943, 41, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨913, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨707, 279, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 279 = 180 by decide +kernel]; norm_num⟩
  · exact ⟨917, 70, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 70 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨943, 45, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 45 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨917, 72, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 72 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨975, 15, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 15 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨975, 16, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 16 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨975, 17, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨917, 76, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 76 = 36 by decide +kernel]; norm_num⟩
  · exact ⟨917, 77, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 77 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨975, 20, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 20 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨837, 159, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 159 = 104 by decide +kernel]; norm_num⟩
  · exact ⟨913, 84, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 84 = 24 by decide +kernel]; norm_num⟩
  · exact ⟨975, 23, by decide, by decide, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact ⟨975, 24, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 24 = 8 by decide +kernel]; norm_num⟩
  · exact ⟨907, 93, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 93 = 60 by decide +kernel]; norm_num⟩
  · exact ⟨957, 44, by decide, by decide, by decide, by norm_num, by norm_num, by rw [show Nat.totient 44 = 20 by decide +kernel]; norm_num⟩
