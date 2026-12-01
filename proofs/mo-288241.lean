import OMAStatements.S_mo_288241

/-!
Disproof of MathOverflow 288241's proposed sufficient condition for the automorphism group of the
modular product `X ◇ Y`.

Take `X = P₄` (the path on 4 vertices) and `Y = C₅` (the 5-cycle). Both graphs and their
complements are connected, and `X` cannot be isomorphic to `Y` or `Yᶜ` because `|V(X)| = 4 ≠ 5 =
|V(Y)|`. However, both `P₄` and `C₅` are self-complementary, with isomorphisms `τ₁ : P₄ ≃g P₄ᶜ`
and `τ₂ : C₅ ≃g C₅ᶜ`. The product map `φ (x, y) = (τ₁ x, τ₂ y)` swaps the two adjacency clauses of
`P₄ ◇ C₅`, so `φ ∈ Aut(P₄ ◇ C₅)`, yet it cannot be written as `(σ₁ x, σ₂ y)` with `σ₁ ∈ Aut(P₄)`
because `σ₁` would have to equal `τ₁`, which maps the edge `{0, 1}` of `P₄` to the non-edge `{2, 0}`.
-/

namespace OMA.P_mo_288241

open OMA.S_mo_288241

/-- The path graph `P₄` on `Fin 4` with edges `0-1-2-3`. -/
def P4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

instance : DecidableRel P4.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- The 5-cycle `C₅` on `Fin 5`. -/
def C5 : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by fin_cases i <;> simp at h⟩

instance : DecidableRel C5.Adj := fun i j =>
  inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1))

/-- Forward map of the self-complement isomorphism `P₄ ≃g P₄ᶜ`: `0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1`. -/
def tau1Fun : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 0
  | 2 => 3
  | 3 => 1

/-- Inverse map of `tau1Fun`: `0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 2`. -/
def tau1Inv : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | 3 => 2

def tau1 : P4 ≃g P4ᶜ where
  toFun := tau1Fun
  invFun := tau1Inv
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> decide

/-- Self-complement isomorphism `C₅ ≃g C₅ᶜ` given by multiplication by `2` mod `5`. -/
def tau2 : C5 ≃g C5ᶜ where
  toFun x := 2 * x
  invFun x := 3 * x
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> decide

lemma P4_connected : P4.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ x : Fin 4, P4.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : P4.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : P4.Adj 1 2))
    · exact ((SimpleGraph.Adj.reachable (by decide : P4.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : P4.Adj 1 2))).trans
        (SimpleGraph.Adj.reachable (by decide : P4.Adj 2 3))
  exact (h0 u).symm.trans (h0 v)

lemma C5_connected : C5.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ x : Fin 5, C5.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : C5.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : C5.Adj 1 2))
    · exact (SimpleGraph.Adj.reachable (by decide : C5.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : C5.Adj 4 3))
    · exact SimpleGraph.Adj.reachable (by decide : C5.Adj 0 4)
  exact (h0 u).symm.trans (h0 v)

lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := e.toEquiv.nonempty_congr.mp hG.nonempty
  refine ⟨fun u v => ?_⟩
  have hr : G.Reachable (e.symm u) (e.symm v) := hG.preconnected _ _
  have hr' : H.Reachable (e (e.symm u)) (e (e.symm v)) := hr.map e.toHom
  simpa using hr'

lemma P4c_connected : P4ᶜ.Connected := connected_of_iso tau1 P4_connected

lemma C5c_connected : C5ᶜ.Connected := connected_of_iso tau2 C5_connected

lemma modularProduct_adj {V W : Type*} (X : SimpleGraph V) (Y : SimpleGraph W)
    (p q : V × W) :
    (modularProduct X Y).Adj p q ↔
      (X.Adj p.1 q.1 ∧ Y.Adj p.2 q.2) ∨ (Xᶜ.Adj p.1 q.1 ∧ Yᶜ.Adj p.2 q.2) := by
  unfold modularProduct
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨hx.symm, hy.symm⟩
      · exact Or.inr ⟨hx.symm, hy.symm⟩
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    rcases h with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact X.ne_of_adj hx rfl
    · exact Xᶜ.ne_of_adj hx rfl

/-- Non-standard automorphism `(x, y) ↦ (τ₁ x, τ₂ y)` of `P₄ ◇ C₅`. -/
def phi : modularProduct P4 C5 ≃g modularProduct P4 C5 where
  toFun p := (tau1 p.1, tau2 p.2)
  invFun p := (tau1.symm p.1, tau2.symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_rel_iff' {p q} := by
    simp only [modularProduct_adj, Equiv.coe_fn_mk]
    have h1 : P4.Adj (tau1 p.1) (tau1 q.1) ↔ P4ᶜ.Adj p.1 q.1 := by
      have hm := tau1.map_rel_iff (a := p.1) (b := q.1)
      have hne : tau1 p.1 ≠ tau1 q.1 ↔ p.1 ≠ q.1 := tau1.injective.ne_iff
      simp only [SimpleGraph.compl_adj] at hm ⊢
      constructor
      · intro h
        exact ⟨hne.mp (P4.ne_of_adj h), fun hp => (hm.mpr hp).2 h⟩
      · rintro ⟨hne', hna⟩
        by_contra h
        exact hna (hm.mp ⟨hne.mpr hne', h⟩)
    have h1c : P4ᶜ.Adj (tau1 p.1) (tau1 q.1) ↔ P4.Adj p.1 q.1 := tau1.map_rel_iff
    have h2 : C5.Adj (tau2 p.2) (tau2 q.2) ↔ C5ᶜ.Adj p.2 q.2 := by
      have hm := tau2.map_rel_iff (a := p.2) (b := q.2)
      have hne : tau2 p.2 ≠ tau2 q.2 ↔ p.2 ≠ q.2 := tau2.injective.ne_iff
      simp only [SimpleGraph.compl_adj] at hm ⊢
      constructor
      · intro h
        exact ⟨hne.mp (C5.ne_of_adj h), fun hp => (hm.mpr hp).2 h⟩
      · rintro ⟨hne', hna⟩
        by_contra h
        exact hna (hm.mp ⟨hne.mpr hne', h⟩)
    have h2c : C5ᶜ.Adj (tau2 p.2) (tau2 q.2) ↔ C5.Adj p.2 q.2 := tau2.map_rel_iff
    rw [h1, h2, h1c, h2c]
    tauto

end OMA.P_mo_288241

open OMA.P_mo_288241 OMA.S_mo_288241 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288241.main) := by
  intro h
  have hEmpty1 : IsEmpty (P4 ≃g C5) := ⟨fun e => by
    have := Fintype.card_congr e.toEquiv
    simp at this⟩
  have hEmpty2 : IsEmpty (P4 ≃g C5ᶜ) := ⟨fun e => by
    have := Fintype.card_congr e.toEquiv
    simp at this⟩
  obtain ⟨σ₁, σ₂, hφ⟩ := h 4 5 P4 C5 P4_connected C5_connected P4c_connected C5c_connected
    hEmpty1 hEmpty2 phi
  have h0 : σ₁ 0 = 2 := congrArg Prod.fst (hφ 0 0).symm
  have h1 : σ₁ 1 = 0 := congrArg Prod.fst (hφ 1 0).symm
  have hadj : P4.Adj (σ₁ 0) (σ₁ 1) := σ₁.map_rel_iff.mpr (by decide : P4.Adj 0 1)
  rw [h0, h1] at hadj
  exact absurd hadj (by decide)
