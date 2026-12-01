import OMAStatements.S_mo_196474
import Mathlib
noncomputable section
open OMA.S_mo_196474
namespace Example196474
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev K := ℚ_[3]
abbrev X := V 3 3
private lemma addlt {a b : K} (h : ‖a‖ < 1) (g : ‖b‖ < 1) : ‖a+b‖ < 1 := (Padic.nonarchimedean _ _).trans_lt (max_lt h g)
private lemma mullt {a b : K} (h : ‖a‖ ≤ 1) (g : ‖b‖ < 1) : ‖a*b‖ < 1 := by rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg b)]
private def lat (f : X →ₗ[K] K) (g : X →ₗ[K] K) : Submodule ℤ_[3] X where
 carrier := {x | (∀ i, ‖x i‖ ≤ 1) ∧ ‖f x‖ < 1 ∧ ‖g x‖ < 1}
 zero_mem' := by simp
 add_mem' := by intro x y hx hy; exact ⟨fun i => (Padic.nonarchimedean _ _).trans (max_le (hx.1 i) (hy.1 i)), by simpa using addlt hx.2.1 hy.2.1, by simpa using addlt hx.2.2 hy.2.2⟩
 smul_mem' := by
  intro c x hx
  change (∀ i, ‖(c : K) * x i‖ ≤ 1) ∧ ‖f ((c : K) • x)‖ < 1 ∧ ‖g ((c : K) • x)‖ < 1
  have hc : ‖(c : K)‖ ≤ 1 := c.property
  exact ⟨fun i => by rw [norm_mul]; simpa using mul_le_mul hc (hx.1 i) (norm_nonneg _) zero_le_one, by simpa using mullt hc hx.2.1, by simpa using mullt hc hx.2.2⟩
private abbrev e (i : Fin 3) : X →ₗ[K] K := LinearMap.proj i
private abbrev L := lat (e 0 - e 2) (e 1 - e 2)
private abbrev M := lat (e 0 + e 1 + e 2) 0
private lemma ml (x : X) : x ∈ L ↔ (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0-x 2‖ < 1 ∧ ‖x 1-x 2‖ < 1 := Iff.rfl
private lemma mm (x : X) : x ∈ M ↔ (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0+x 1+x 2‖ < 1 := by change (_ ∧ _ ∧ ‖(0:K)‖ < 1) ↔ _; simp [e]
private lemma sublt {a b : K} (h : ‖a‖ < 1) (g : ‖b‖ < 1) : ‖a-b‖ < 1 := by simpa [sub_eq_add_neg] using addlt h (b := -b) (by simpa using g)
private def good (d : X) := (∀ i, ‖d i‖ ≤ 1) ∧ ‖d 0-d 2‖ < 1 ∧ ‖d 1-d 2‖ < 1
private def preserves (d : X) (N : Submodule ℤ_[3] X) := ∀ x ∈ N, d*x ∈ N
private lemma pl (d : X) : preserves d L ↔ good d := by
 constructor
 · intro h; simpa [good, ml] using (ml _).mp (h 1 (by simp [ml]))
 · rintro ⟨hd,h0,h1⟩ x hx
   obtain ⟨hx,a,b⟩ := (ml _).mp hx
   have aux (i : Fin 3) (u : ‖d i-d 2‖ < 1) (v : ‖x i-x 2‖ < 1) : ‖d i*x i-d 2*x 2‖ < 1 := by
    convert addlt (mullt (hd 2) v) (mullt (hx i) u) using 2 <;> ring
   exact (ml _).mpr ⟨fun i => by change ‖d i*x i‖ ≤ 1; rw [norm_mul]; simpa using mul_le_mul (hd i) (hx i) (norm_nonneg _) zero_le_one, aux 0 h0 a, aux 1 h1 b⟩
private def a : X := ![1,0,-1]
private def b : X := ![0,1,-1]
private lemma am : a ∈ M := by
 rw [mm]; constructor
 · intro i; fin_cases i <;> norm_num [a]
 · change ‖(1:K)+0+ -1‖ < 1; norm_num
private lemma bm : b ∈ M := by
 rw [mm]; constructor
 · intro i; fin_cases i <;> norm_num [b]
 · change ‖(0:K)+1+ -1‖ < 1; norm_num
private lemma pm (d : X) : preserves d M ↔ good d := by
 constructor
 · intro h
   obtain ⟨ha,ua⟩ := (mm _).mp (h a am)
   obtain ⟨hb,ub⟩ := (mm _).mp (h b bm)
   refine ⟨?_, by simpa [a,sub_eq_add_neg] using ua, by simpa [b,sub_eq_add_neg] using ub⟩
   intro i; fin_cases i
   · simpa [a] using ha 0
   · simpa [b] using hb 1
   · simpa [a] using ha 2
 · rintro ⟨hd,u,v⟩ x hx
   obtain ⟨hx,w⟩ := (mm _).mp hx
   apply (mm _).mpr
   refine ⟨fun i => by change ‖d i*x i‖ ≤ 1; rw [norm_mul]; simpa using mul_le_mul (hd i) (hx i) (norm_nonneg _) zero_le_one, ?_⟩
   change ‖d 0*x 0+d 1*x 1+d 2*x 2‖ < 1
   convert addlt (addlt (mullt (hx 0) u) (mullt (hx 1) v)) (mullt (hd 2) w) using 2 <;> ring
private lemma stab (t : Fin 3 → Kˣ) (N : Submodule ℤ_[3] X) : Carries t N N ↔ preserves (fun i => ↑(t i)) N ∧ preserves (fun i => ↑(t i)⁻¹) N := by
 constructor
 · intro h; refine ⟨fun x hx => (h x).mp hx, ?_⟩; intro x hx; apply (h _).mpr; simpa [Pi.mul_apply, ← mul_assoc] using hx
 · rintro ⟨h,g⟩ x; refine ⟨h x, fun hx => ?_⟩
   have hh := g _ hx
   change (fun i => (↑(t i)⁻¹ : K) * ((t i : K) * x i)) ∈ N at hh
   simpa [← mul_assoc] using hh
end Example196474
open Example196474
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
 intro H
 have fl : Full L := by
  refine ⟨1/2,1,by norm_num,?_,fun x hx => ((ml _).mp hx).1⟩
  intro x hx; have h (i) : ‖x i‖ < 1 := (hx i).trans_lt (by norm_num)
  exact (ml _).mpr ⟨fun i => (h i).le, sublt (h _) (h _), sublt (h _) (h _)⟩
 have fm : Full M := by
  refine ⟨1/2,1,by norm_num,?_,fun x hx => ((mm _).mp hx).1⟩
  intro x hx; have h (i) : ‖x i‖ < 1 := (hx i).trans_lt (by norm_num)
  exact (mm _).mpr ⟨fun i => (h i).le, addlt (addlt (h _) (h _)) (h _)⟩
 obtain ⟨t,ht⟩ := H 3 3 (by decide) (by decide) L M fl fm (fun t => by simp only [stab, pl, pm])
 have h1 := ((mm _).mp ((ht 1).mp (by simp [ml]))).1 0
 let x : X := fun i => (↑(t i)⁻¹ : K)*a i
 have hx : x ∈ L := (ht x).mpr (by simpa [x, ← mul_assoc] using am)
 obtain ⟨_,u,v⟩ := (ml _).mp hx
 have w := sublt u v
 have eq : x 0-x 2-(x 1-x 2) = (↑(t 0)⁻¹ : K) := by simp [x,a]
 rw [eq] at w
 have z := mullt (a := (t 0 : K)) (by simpa using h1) w
 simp at z
