import OMAStatements.S_mo_356329

theorem OMA.solution : type_of% @OMA.S_mo_356329.main := by
  intro a b c d h1 h2 h3
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 (h1.trans h2)) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h2.trans h3))]
