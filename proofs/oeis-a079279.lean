import OMAStatements.S_oeis_a079279
import Mathlib

open OMA.S_oeis_a079279 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a079279.main) := by
  intro h
  have hs : ∀ j x y z, a (j + 1) = x → a (j + 2) = y → a (j + 3) = z → a (j + 4) = next x y z := by
    intro j x y z hx hy hz
    subst hx hy hz
    rfl
  have hn : ∀ x y z g : ℕ, (shared (z + g + 1) x y z = 1 ∨ shared (z + g + 1) x y z = 2) →
      (∀ d, d < g → ¬ (shared (z + 1 + d) x y z = 1 ∨ shared (z + 1 + d) x y z = 2)) →
      next x y z = z + g + 1 := by
    intro x y z g h2 h3
    unfold next
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, h2⟩
    · have hne : {m : ℕ | z < m ∧ (shared m x y z = 1 ∨ shared m x y z = 2)}.Nonempty := ⟨z + g + 1, by omega, h2⟩
      apply le_csInf hne
      rintro m ⟨hm, hg⟩
      by_contra hlt
      have e : z + 1 + (m - z - 1) = m := by omega
      exact h3 (m - z - 1) (by omega) (by rw [e]; exact hg)
  have h1 : a 1 = 1 := rfl
  have h2 : a 2 = 2 := rfl
  have h3 : a 3 = 3 := rfl
  have h4 : a 4 = 4 := (hs 0 1 2 3 h1 h2 h3).trans (hn 1 2 3 0 (by decide) (by decide))
  have h5 : a 5 = 8 := (hs 1 2 3 4 h2 h3 h4).trans (hn 2 3 4 3 (by decide) (by decide))
  have h6 : a 6 = 9 := (hs 2 3 4 8 h3 h4 h5).trans (hn 3 4 8 0 (by decide) (by decide))
  have h7 : a 7 = 10 := (hs 3 4 8 9 h4 h5 h6).trans (hn 4 8 9 0 (by decide) (by decide))
  have h8 : a 8 = 14 := (hs 4 8 9 10 h5 h6 h7).trans (hn 8 9 10 3 (by decide) (by decide))
  have h9 : a 9 = 15 := (hs 5 9 10 14 h6 h7 h8).trans (hn 9 10 14 0 (by decide) (by decide))
  have h10 : a 10 = 16 := (hs 6 10 14 15 h7 h8 h9).trans (hn 10 14 15 0 (by decide) (by decide))
  have h11 : a 11 = 21 := (hs 7 14 15 16 h8 h9 h10).trans (hn 14 15 16 4 (by decide) (by decide))
  have h12 : a 12 = 22 := (hs 8 15 16 21 h9 h10 h11).trans (hn 15 16 21 0 (by decide) (by decide))
  have h13 : a 13 = 26 := (hs 9 16 21 22 h10 h11 h12).trans (hn 16 21 22 3 (by decide) (by decide))
  have h14 : a 14 = 27 := (hs 10 21 22 26 h11 h12 h13).trans (hn 21 22 26 0 (by decide) (by decide))
  have h15 : a 15 = 28 := (hs 11 22 26 27 h12 h13 h14).trans (hn 22 26 27 0 (by decide) (by decide))
  have h16 : a 16 = 32 := (hs 12 26 27 28 h13 h14 h15).trans (hn 26 27 28 3 (by decide) (by decide))
  have h17 : a 17 = 33 := (hs 13 27 28 32 h14 h15 h16).trans (hn 27 28 32 0 (by decide) (by decide))
  have h18 : a 18 = 34 := (hs 14 28 32 33 h15 h16 h17).trans (hn 28 32 33 0 (by decide) (by decide))
  have h19 : a 19 = 38 := (hs 15 32 33 34 h16 h17 h18).trans (hn 32 33 34 3 (by decide) (by decide))
  have h20 : a 20 = 39 := (hs 16 33 34 38 h17 h18 h19).trans (hn 33 34 38 0 (by decide) (by decide))
  have h21 : a 21 = 40 := (hs 17 34 38 39 h18 h19 h20).trans (hn 34 38 39 0 (by decide) (by decide))
  have h22 : a 22 = 44 := (hs 18 38 39 40 h19 h20 h21).trans (hn 38 39 40 3 (by decide) (by decide))
  have h23 : a 23 = 45 := (hs 19 39 40 44 h20 h21 h22).trans (hn 39 40 44 0 (by decide) (by decide))
  have h24 : a 24 = 46 := (hs 20 40 44 45 h21 h22 h23).trans (hn 40 44 45 0 (by decide) (by decide))
  have h25 : a 25 = 51 := (hs 21 44 45 46 h22 h23 h24).trans (hn 44 45 46 4 (by decide) (by decide))
  have h26 : a 26 = 52 := (hs 22 45 46 51 h23 h24 h25).trans (hn 45 46 51 0 (by decide) (by decide))
  have h27 : a 27 = 56 := (hs 23 46 51 52 h24 h25 h26).trans (hn 46 51 52 3 (by decide) (by decide))
  have h28 : a 28 = 57 := (hs 24 51 52 56 h25 h26 h27).trans (hn 51 52 56 0 (by decide) (by decide))
  have h29 : a 29 = 58 := (hs 25 52 56 57 h26 h27 h28).trans (hn 52 56 57 0 (by decide) (by decide))
  have h30 : a 30 = 62 := (hs 26 56 57 58 h27 h28 h29).trans (hn 56 57 58 3 (by decide) (by decide))
  have h31 : a 31 = 63 := (hs 27 57 58 62 h28 h29 h30).trans (hn 57 58 62 0 (by decide) (by decide))
  have h32 : a 32 = 64 := (hs 28 58 62 63 h29 h30 h31).trans (hn 58 62 63 0 (by decide) (by decide))
  have h33 : a 33 = 68 := (hs 29 62 63 64 h30 h31 h32).trans (hn 62 63 64 3 (by decide) (by decide))
  have h34 : a 34 = 69 := (hs 30 63 64 68 h31 h32 h33).trans (hn 63 64 68 0 (by decide) (by decide))
  have h35 : a 35 = 70 := (hs 31 64 68 69 h32 h33 h34).trans (hn 64 68 69 0 (by decide) (by decide))
  have h36 : a 36 = 74 := (hs 32 68 69 70 h33 h34 h35).trans (hn 68 69 70 3 (by decide) (by decide))
  have h37 : a 37 = 75 := (hs 33 69 70 74 h34 h35 h36).trans (hn 69 70 74 0 (by decide) (by decide))
  have h38 : a 38 = 76 := (hs 34 70 74 75 h35 h36 h37).trans (hn 70 74 75 0 (by decide) (by decide))
  have h39 : a 39 = 81 := (hs 35 74 75 76 h36 h37 h38).trans (hn 74 75 76 4 (by decide) (by decide))
  have h40 : a 40 = 82 := (hs 36 75 76 81 h37 h38 h39).trans (hn 75 76 81 0 (by decide) (by decide))
  have h41 : a 41 = 86 := (hs 37 76 81 82 h38 h39 h40).trans (hn 76 81 82 3 (by decide) (by decide))
  have h42 : a 42 = 87 := (hs 38 81 82 86 h39 h40 h41).trans (hn 81 82 86 0 (by decide) (by decide))
  have h43 : a 43 = 88 := (hs 39 82 86 87 h40 h41 h42).trans (hn 82 86 87 0 (by decide) (by decide))
  have h44 : a 44 = 92 := (hs 40 86 87 88 h41 h42 h43).trans (hn 86 87 88 3 (by decide) (by decide))
  have h45 : a 45 = 93 := (hs 41 87 88 92 h42 h43 h44).trans (hn 87 88 92 0 (by decide) (by decide))
  have h46 : a 46 = 94 := (hs 42 88 92 93 h43 h44 h45).trans (hn 88 92 93 0 (by decide) (by decide))
  have h47 : a 47 = 98 := (hs 43 92 93 94 h44 h45 h46).trans (hn 92 93 94 3 (by decide) (by decide))
  have h48 : a 48 = 99 := (hs 44 93 94 98 h45 h46 h47).trans (hn 93 94 98 0 (by decide) (by decide))
  have h49 : a 49 = 100 := (hs 45 94 98 99 h46 h47 h48).trans (hn 94 98 99 0 (by decide) (by decide))
  have h50 : a 50 = 104 := (hs 46 98 99 100 h47 h48 h49).trans (hn 98 99 100 3 (by decide) (by decide))
  have h51 : a 51 = 105 := (hs 47 99 100 104 h48 h49 h50).trans (hn 99 100 104 0 (by decide) (by decide))
  have h52 : a 52 = 106 := (hs 48 100 104 105 h49 h50 h51).trans (hn 100 104 105 0 (by decide) (by decide))
  have h53 : a 53 = 111 := (hs 49 104 105 106 h50 h51 h52).trans (hn 104 105 106 4 (by decide) (by decide))
  have h54 : a 54 = 112 := (hs 50 105 106 111 h51 h52 h53).trans (hn 105 106 111 0 (by decide) (by decide))
  have h55 : a 55 = 116 := (hs 51 106 111 112 h52 h53 h54).trans (hn 106 111 112 3 (by decide) (by decide))
  have h56 : a 56 = 117 := (hs 52 111 112 116 h53 h54 h55).trans (hn 111 112 116 0 (by decide) (by decide))
  have h57 : a 57 = 118 := (hs 53 112 116 117 h54 h55 h56).trans (hn 112 116 117 0 (by decide) (by decide))
  have h58 : a 58 = 122 := (hs 54 116 117 118 h55 h56 h57).trans (hn 116 117 118 3 (by decide) (by decide))
  have h59 : a 59 = 123 := (hs 55 117 118 122 h56 h57 h58).trans (hn 117 118 122 0 (by decide) (by decide))
  have h60 : a 60 = 124 := (hs 56 118 122 123 h57 h58 h59).trans (hn 118 122 123 0 (by decide) (by decide))
  have h61 : a 61 = 128 := (hs 57 122 123 124 h58 h59 h60).trans (hn 122 123 124 3 (by decide) (by decide))
  have h62 : a 62 = 129 := (hs 58 123 124 128 h59 h60 h61).trans (hn 123 124 128 0 (by decide) (by decide))
  have h63 : a 63 = 130 := (hs 59 124 128 129 h60 h61 h62).trans (hn 124 128 129 0 (by decide) (by decide))
  have h64 : a 64 = 134 := (hs 60 128 129 130 h61 h62 h63).trans (hn 128 129 130 3 (by decide) (by decide))
  have h65 : a 65 = 135 := (hs 61 129 130 134 h62 h63 h64).trans (hn 129 130 134 0 (by decide) (by decide))
  have h66 : a 66 = 136 := (hs 62 130 134 135 h63 h64 h65).trans (hn 130 134 135 0 (by decide) (by decide))
  have h67 : a 67 = 141 := (hs 63 134 135 136 h64 h65 h66).trans (hn 134 135 136 4 (by decide) (by decide))
  have h68 : a 68 = 142 := (hs 64 135 136 141 h65 h66 h67).trans (hn 135 136 141 0 (by decide) (by decide))
  have h69 : a 69 = 146 := (hs 65 136 141 142 h66 h67 h68).trans (hn 136 141 142 3 (by decide) (by decide))
  have h70 : a 70 = 147 := (hs 66 141 142 146 h67 h68 h69).trans (hn 141 142 146 0 (by decide) (by decide))
  have h71 : a 71 = 148 := (hs 67 142 146 147 h68 h69 h70).trans (hn 142 146 147 0 (by decide) (by decide))
  have h72 : a 72 = 152 := (hs 68 146 147 148 h69 h70 h71).trans (hn 146 147 148 3 (by decide) (by decide))
  have h73 : a 73 = 153 := (hs 69 147 148 152 h70 h71 h72).trans (hn 147 148 152 0 (by decide) (by decide))
  have h74 : a 74 = 154 := (hs 70 148 152 153 h71 h72 h73).trans (hn 148 152 153 0 (by decide) (by decide))
  have h75 : a 75 = 158 := (hs 71 152 153 154 h72 h73 h74).trans (hn 152 153 154 3 (by decide) (by decide))
  have h76 : a 76 = 159 := (hs 72 153 154 158 h73 h74 h75).trans (hn 153 154 158 0 (by decide) (by decide))
  have h77 : a 77 = 160 := (hs 73 154 158 159 h74 h75 h76).trans (hn 154 158 159 0 (by decide) (by decide))
  have h78 : a 78 = 164 := (hs 74 158 159 160 h75 h76 h77).trans (hn 158 159 160 3 (by decide) (by decide))
  have h79 : a 79 = 165 := (hs 75 159 160 164 h76 h77 h78).trans (hn 159 160 164 0 (by decide) (by decide))
  have h80 : a 80 = 166 := (hs 76 160 164 165 h77 h78 h79).trans (hn 160 164 165 0 (by decide) (by decide))
  have h81 : a 81 = 171 := (hs 77 164 165 166 h78 h79 h80).trans (hn 164 165 166 4 (by decide) (by decide))
  have h82 : a 82 = 172 := (hs 78 165 166 171 h79 h80 h81).trans (hn 165 166 171 0 (by decide) (by decide))
  have h83 : a 83 = 176 := (hs 79 166 171 172 h80 h81 h82).trans (hn 166 171 172 3 (by decide) (by decide))
  have h84 : a 84 = 177 := (hs 80 171 172 176 h81 h82 h83).trans (hn 171 172 176 0 (by decide) (by decide))
  have h85 : a 85 = 178 := (hs 81 172 176 177 h82 h83 h84).trans (hn 172 176 177 0 (by decide) (by decide))
  have h86 : a 86 = 182 := (hs 82 176 177 178 h83 h84 h85).trans (hn 176 177 178 3 (by decide) (by decide))
  have h87 : a 87 = 183 := (hs 83 177 178 182 h84 h85 h86).trans (hn 177 178 182 0 (by decide) (by decide))
  have h88 : a 88 = 184 := (hs 84 178 182 183 h85 h86 h87).trans (hn 178 182 183 0 (by decide) (by decide))
  have h89 : a 89 = 188 := (hs 85 182 183 184 h86 h87 h88).trans (hn 182 183 184 3 (by decide) (by decide))
  have h90 : a 90 = 189 := (hs 86 183 184 188 h87 h88 h89).trans (hn 183 184 188 0 (by decide) (by decide))
  have h91 : a 91 = 190 := (hs 87 184 188 189 h88 h89 h90).trans (hn 184 188 189 0 (by decide) (by decide))
  have h92 : a 92 = 194 := (hs 88 188 189 190 h89 h90 h91).trans (hn 188 189 190 3 (by decide) (by decide))
  have h93 : a 93 = 195 := (hs 89 189 190 194 h90 h91 h92).trans (hn 189 190 194 0 (by decide) (by decide))
  have h94 : a 94 = 196 := (hs 90 190 194 195 h91 h92 h93).trans (hn 190 194 195 0 (by decide) (by decide))
  have h95 : a 95 = 201 := (hs 91 194 195 196 h92 h93 h94).trans (hn 194 195 196 4 (by decide) (by decide))
  have h96 : a 96 = 202 := (hs 92 195 196 201 h93 h94 h95).trans (hn 195 196 201 0 (by decide) (by decide))
  have h97 : a 97 = 203 := (hs 93 196 201 202 h94 h95 h96).trans (hn 196 201 202 0 (by decide) (by decide))
  have key := h 97 (by norm_num)
  rw [show 97 - 1 = 96 from rfl, show 97 - 14 = 83 from rfl, show 97 - 15 = 82 from rfl, h97, h96, h83, h82] at key
  norm_num at key
