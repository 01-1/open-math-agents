import OMAStatements.S_mo_193658
import Mathlib
open OMA.S_mo_193658

private theorem splitSpec {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → Bool) (t : ℝ) : Eig (liftAdj G f) t ↔ Eig (base G) t ∨ Eig (signed G f) t := by
  constructor
  · rintro ⟨x, hx, he⟩
    let p := fun i => x (i,true) + x (i,false)
    let m := fun i => x (i,true) - x (i,false)
    by_cases hp : p = 0
    · right
      refine ⟨m, ?_, ?_⟩
      · intro hm
        apply hx
        funext ⟨i,b⟩
        have h1 : x (i,true) + x (i,false) = 0 := congrFun hp i
        have h2 : x (i,true) - x (i,false) = 0 := congrFun hm i
        cases b <;> change _ = (0 : ℝ) <;> linarith
      · intro i
        rw [show signed G f m i = liftAdj G f x (i,true) - liftAdj G f x (i,false) by
          unfold signed liftAdj
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          cases h : f i j <;> simp [m,h] <;> ring]
        rw [he, he]; dsimp [m]; ring
    · left
      refine ⟨p, hp, ?_⟩
      intro i
      rw [show base G p i = liftAdj G f x (i,true) + liftAdj G f x (i,false) by
        unfold base liftAdj
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases h : f i j <;> simp [p,h,add_comm]]
      rw [he, he]; dsimp [p]; ring
  · rintro (⟨x,hx,he⟩ | ⟨x,hx,he⟩)
    · refine ⟨fun ib => x ib.1, ?_, ?_⟩
      · intro h; apply hx; funext i; exact congrFun h (i,true)
      · rintro ⟨i,b⟩; exact he i
    · let y : V × Bool → ℝ := fun ib => if ib.2 then x ib.1 else -x ib.1
      refine ⟨y, ?_, ?_⟩
      · intro h; apply hx; funext i; exact congrFun h (i,true)
      · rintro ⟨i,b⟩
        cases b
        · rw [show liftAdj G f y (i,false) = -signed G f x i by
            unfold liftAdj signed
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro j _
            cases h : f i j <;> simp [y,h]]
          rw [he]; simp [y]
        · rw [show liftAdj G f y (i,true) = signed G f x i by
            unfold liftAdj signed
            apply Finset.sum_congr rfl
            intro j _
            cases h : f i j <;> simp [y,h]]
          rw [he]; simp [y]

theorem OMA.solution : type_of% @OMA.S_mo_193658.main := by
  intro V _ _ G _ d hd hconn hreg f hsym
  refine ⟨splitSpec G f, ?_⟩
  intro hgood
  constructor
  · intro h t ht
    exact h t ((splitSpec G f t).2 (.inl ht))
  · intro h t ht
    rcases (splitSpec G f t).1 ht with hold | hnew
    · exact h t hold
    · exact .inr (.inr (hgood t hnew))
