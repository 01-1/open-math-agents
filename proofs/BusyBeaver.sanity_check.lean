import FormalConjectures.Wikipedia.BusyBeaver

open Turing Turing.BusyBeaver

theorem OMA.solution : type_of% @BusyBeaver.sanity_check := by
  intro n _
  unfold BusyBeaver.BB
  let S := {N : ℕ | ∃ C : BusyBeaver.Candidate n, C.M.haltingNumber = ↑N}
  let T := {N | ∃ (M : Machine (Fin 2) (Fin n)) (_ : M.IsHalting), M.haltingNumber = N}
  have he : T = (fun k : ℕ => (k : ℕ∞)) '' S := by
    ext N; constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
      obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (sInf_le ⟨k, hk, rfl⟩ : M.haltingNumber ≤ ↑k))
      exact ⟨l, ⟨⟨Fin 2, Fin n, inferInstance, by simp, inferInstance, inferInstance,
        by simp, inferInstance, M, hM⟩, hl.symm⟩, hl⟩
    · rintro ⟨k, ⟨C, hC⟩, rfl⟩
      have eqv : ∀ {α : Type} [Fintype α] [Inhabited α] {m : ℕ} [NeZero m],
          Fintype.card α = m → ∃ e : α ≃ Fin m, e default = default := fun h => by
        let e := Fintype.equivFinOfCardEq h
        exact ⟨e.trans (Equiv.swap (e default) default), by simp⟩
      obtain ⟨eΓ, hΓ⟩ := eqv C.Γ_card
      obtain ⟨eΛ, hΛ⟩ := eqv C.Λ_card
      let M' : Machine (Fin 2) (Fin n) := fun q a => (C.M (eΛ.symm q) (eΓ.symm a)).map
        fun (q', s) => (q'.map eΛ, Stmt.write (eΓ s.symbol) s.dir)
      let cfg : Cfg C.Γ C.Λ → Cfg (Fin 2) (Fin n) := fun c => ⟨c.q.map eΛ, c.tape.map ⟨eΓ, hΓ⟩⟩
      have hstep : ∀ c, M'.step (cfg c) = (C.M.step c).map cfg := by
        rintro ⟨_ | q, T⟩; rfl
        simp only [cfg, Option.map_some, Machine.step, M', Tape.map_fst]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rcases C.M q T.head with _ | ⟨q', ⟨s, d⟩⟩; rfl
        simp [cfg, Tape.map_move, Tape.map_write]
      have hhalts : ∀ m, M'.HaltsAfter (Machine.init []) m ↔ C.M.HaltsAfter (Machine.init []) m := by
        intro m
        have hsemi : Function.Semiconj (Option.map cfg) (·.bind C.M.step) (·.bind M'.step) := by
          rintro (_ | c); rfl; exact (hstep c).symm
        have e := hsemi.iterate_right (m + 1) (some (Machine.init []))
        change (C.M.multiStep (Machine.init []) (m + 1)).map cfg =
          M'.multiStep (cfg (Machine.init [])) (m + 1) at e
        have h0 : cfg (Machine.init []) = Machine.init [] := by
          simp [cfg, Machine.init, hΛ, Tape.map_mk₁]
        rw [h0] at e
        rw [Machine.HaltsAfter, Machine.HaltsAfter, ← e, Option.map_eq_none_iff]
      exact ⟨M', (Machine.isHalting_iff_exists_haltsAt _).mpr <| by
        simpa only [hhalts] using (Machine.isHalting_iff_exists_haltsAt _).mp C.M_isHalting,
        (by simp only [Machine.haltingNumber, hhalts] : M'.haltingNumber = C.M.haltingNumber).trans hC⟩
  have : Finite (Stmt (Fin 2)) := Finite.of_surjective
    (fun p : Fin 2 × Bool => Stmt.write p.1 (if p.2 then Dir.left else Dir.right))
    (by rintro ⟨a, d⟩; cases d <;> first | exact ⟨(a, true), rfl⟩ | exact ⟨(a, false), rfl⟩)
  have : Finite (Machine (Fin 2) (Fin n)) := by unfold Machine; infer_instance
  have hfin : T.Finite := (Set.finite_range fun M : Machine (Fin 2) (Fin n) =>
    M.haltingNumber).subset fun _ ⟨M, _, h⟩ => ⟨M, h⟩
  have hbdd : BddAbove S :=
    (Set.Finite.of_finite_image (he ▸ hfin) fun _ _ _ _ h => by exact_mod_cast h).bddAbove
  change (↑(sSup S) : ℕ∞) = sSup T
  rw [he, ENat.natCast_sSup hbdd, sSup_image]
