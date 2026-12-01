import OMAStatements.S_mo_432960
import Mathlib
open Set Filter Topology OMA.S_mo_432960 Order
open scoped Cardinal Ordinal
private theorem bound (g : ℕ → I) : ∃ b, ∀ n, g n < b := by
  let a (n : ℕ) := ((Ordinal.ToType.mk.symm (g n)).val)
  have ha (n) : a n < Ordinal.omega 1 := (Ordinal.ToType.mk.symm (g n)).property
  have he : Cardinal.aleph.{0} 1 = succ Cardinal.aleph0 := by simpa using Cardinal.aleph_succ.{0} 0
  have hr : (Cardinal.aleph.{0} 1).IsRegular := he ▸ Cardinal.isRegular_succ le_rfl
  have hco : Cardinal.mk ℕ < (Ordinal.omega.{0} 1).cof := by rw [← Cardinal.ord_aleph, hr.cof_ord, he, Cardinal.mk_nat]; exact lt_succ _
  have hl := Cardinal.isSuccLimit_omega.{0} 1
  have H := Ordinal.iSup_lt_of_lt_cof hco (fun n => hl.succ_lt (ha n))
  refine ⟨Ordinal.ToType.mk ⟨_, H⟩, fun n => ?_⟩
  apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
  rw [OrderIso.symm_apply_apply]
  change a n < ⨆ i, succ (a i)
  exact (lt_succ _).trans_le (Ordinal.le_iSup _ _)
theorem OMA.solution : type_of% @OMA.S_mo_432960.main := by
  classical
  intro U f h
  let R := Set.range f
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.exists_countable_dense R
  have : Nonempty I := ⟨Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩⟩
  have : Nonempty R := ⟨⟨_, mem_range_self (Classical.arbitrary I)⟩⟩
  obtain ⟨d, hd⟩ := hsc.exists_eq_range hs.nonempty
  choose g hg using fun n => (d n).property
  obtain ⟨b,hb⟩ := bound g
  have hc := hs (⟨f b, mem_range_self b⟩ : R)
  rw [hd, mem_closure_iff_seq_limit] at hc
  obtain ⟨v,hv,ht⟩ := hc
  choose k hk using hv
  let F := (Ultrafilter.of atTop).map (fun i => g (k i))
  refine ⟨F, ?_⟩
  change ∀ᶠ i in (Ultrafilter.of atTop : Ultrafilter ℕ), {n | {a | f (g (k i)) n < f a n} ∈ F} ∈ U
  apply Eventually.of_forall
  intro i
  filter_upwards [h _ _ (hb (k i))] with n hn
  have H := ((continuous_apply n).comp continuous_subtype_val).continuousAt.tendsto.comp ht
  change Tendsto (fun j => (v j).val n) atTop (𝓝 (f b n)) at H
  have HH := H.eventually (eventually_gt_nhds hn)
  change ∀ᶠ j in (Ultrafilter.of atTop : Ultrafilter ℕ), f (g (k i)) n < f (g (k j)) n
  filter_upwards [HH.filter_mono (Ultrafilter.of_le atTop)] with j hj
  simpa only [hg, hk] using hj
