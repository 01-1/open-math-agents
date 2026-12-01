import OMAStatements.S_mo_136886

theorem OMA.solution : type_of% @OMA.S_mo_136886.main := by
  intro z a b
  simp only [OMA.S_mo_136886.smooth]
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨ha, hb⟩ p hp hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact ha p hp h
    · exact hb p hp h
