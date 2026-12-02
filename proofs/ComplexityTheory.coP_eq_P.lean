import FormalConjectures.Millennium.PvsNP
open ComplexityTheory
theorem OMA.solution : type_of% @ComplexityTheory.coP_eq_P := by
  have c (L) : L ∈ P → Lᶜ ∈ P := fun ⟨M⟩ =>
    ⟨{ M with
      outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
      outputsFun a := by
        simpa [Equiv.boolNot, BitstringEncoding.toEncoding] using M.outputsFun a }⟩
  ext L
  exact ⟨fun h => compl_compl L ▸ c _ h, c L⟩
