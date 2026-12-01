import OMAStatements.S_mo_440240

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hdf hg hdg
  have h := (hf.mul hdg).sub (hg.mul hdf)
  rw [hf.deriv, hg.deriv] at h
  exact h.congr_deriv (by ring)
