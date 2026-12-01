import OMAStatements.S_mo_152578

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e h i j
  constructor
  · rintro ⟨u,v,huv,hu,hv⟩ he
    exact c.valid huv (hu.trans (e.injective (he.trans hv.symm)))
  · intro hij
    by_contra! hno
    let b := e.symm j
    have hib : i ≠ b := by
      intro he
      exact hij (by simpa [b] using congrArg e he)
    have hn (u v : V) (huv : G.Adj u v) (hu : c u = i) (hv : c v = b) : False :=
      hno u v huv hu (by simpa [b] using congrArg e hv)
    let m (k : Fin n) := if k = b then i else k
    have hm (k : Fin n) : m k ≠ b := by
      by_cases hk : k = b <;> simp [m,hk,hib]
    have hm' (u v : V) (huv : G.Adj u v) : m (c u) ≠ m (c v) := by
      intro he
      by_cases hu : c u = b <;> by_cases hv : c v = b
      · exact c.valid huv (hu.trans hv.symm)
      · apply hn v u huv.symm _ hu
        simpa [m,hu,hv] using he.symm
      · apply hn u v huv _ hv
        simpa [m,hu,hv] using he
      · apply c.valid huv
        simpa [m,hu,hv] using he
    let d : G.Coloring (Fin n) := Coloring.mk (fun u => m (c u)) (fun {u v} => hm' u v)
    obtain ⟨u,hu⟩ := (le_chromaticNumber_iff_forall_surjective.mp h d) b
    exact hm (c u) hu
