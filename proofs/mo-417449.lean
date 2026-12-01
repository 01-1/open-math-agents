import OMAStatements.S_mo_417449
import Mathlib.RingTheory.AdicCompletion.Functoriality

theorem OMA.solution : type_of% @OMA.S_mo_417449.main := by
  intro A _ _ completionNoetherian
  constructor
  · intro h J _
    have : IsNoetherianRing A := h
    infer_instance
  · intro closed
    let m := IsLocalRing.maximalIdeal A
    let B := AdicCompletion m A
    let f := algebraMap A B
    have : IsNoetherianRing B := completionNoetherian
    -- Extend an ideal to the completion and contract it using the separated quotient.
    have contract (J : Ideal A) (hJ : J.FG) : (J.map f).comap f = J := by
      have : IsHausdorff m (A ⧸ J) := closed J hJ
      let q : B →ₗ[B] AdicCompletion m (A ⧸ J) := AdicCompletion.map m J.mkQ
      have hq (x : A) : q (f x) = AdicCompletion.of m (A ⧸ J) (J.mkQ x) := by
        exact AdicCompletion.map_of m J.mkQ x
      have hker : J.map f ≤ q.ker := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        change q (f x) = 0
        rw [hq x, show J.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero J).mpr hx, map_zero]
      refine le_antisymm ?_ Ideal.le_comap_map
      intro x hx
      have hzero : q (f x) = 0 := LinearMap.mem_ker.mp (hker hx)
      apply (Submodule.Quotient.mk_eq_zero J).mp
      change J.mkQ x = 0
      apply AdicCompletion.of_injective m (A ⧸ J)
      rw [← hq x, hzero, map_zero]
    -- The ascending chain condition on finitely generated ideals suffices.
    let extension : {J : Ideal A // J.FG} ↪o Ideal B :=
      OrderEmbedding.ofMapLEIff (fun J => J.1.map f) (by
        intro J K
        change J.1.map f ≤ K.1.map f ↔ J.1 ≤ K.1
        rw [Ideal.map_le_iff_le_comap, contract K.1 K.2])
    exact isNoetherian_iff_fg_wellFounded.mpr extension.dual.wellFoundedLT
