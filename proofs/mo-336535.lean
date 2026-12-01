import OMAStatements.S_mo_336535
import Mathlib
open OMA.S_mo_336535
private theorem key {X Y : Type} (f : X → Y) (s : Set X) : (keyMat f).Indep s ↔ Set.InjOn f s := by simp [keyMat, Matroid.comap_indep_iff]
private theorem eq_of_key {C E I : Type} {S : C → Set E} (a : ∀ c, S c ↪ I) {u v : C} (x : S u) (y : S v) (ec : u = v) (e : a u x = a v y) : x.val = y.val := by
 subst v; exact congrArg Subtype.val ((a u).injective e)
theorem OMA.solution : type_of% @OMA.S_mo_336535.main := by
 classical
 intro E _ m n d A B k
 simp only [key]
 constructor
 · rintro ⟨S,hS,g,hg⟩
   choose a ha using fun c => (hS c).1
   choose b hb using fun c => (hS c).2
   have ex (i : Fin k) : ∃ c, g i ∈ S c := by rw [← Set.mem_iUnion, ← hg]; exact Set.mem_range_self i
   choose c hc using ex
   let x (i : Fin k) : S (c i) := ⟨g i,hc i⟩
   let r (i : Fin k) : Record A B d := ⟨(g i,c i,a _ (x i),b _ (x i)),ha _ _,hb _ _⟩
   let h : Fin k ↪ Record A B d := ⟨r,fun i j e => g.injective (congrArg (fun p => p.val.1) e)⟩
   refine ⟨h,?_,?_,?_⟩
   · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e; exact congrArg h (g.injective e)
   · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
     obtain ⟨ec,ea⟩ := Prod.mk.inj e
     exact congrArg h (g.injective (eq_of_key a (x i) (x j) ec ea))
   · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
     obtain ⟨ec,eb⟩ := Prod.mk.inj e
     exact congrArg h (g.injective (eq_of_key b (x i) (x j) ec eb))
 · rintro ⟨h,he,ha,hb⟩
   let g : Fin k ↪ E := ⟨fun i => (h i).val.1,fun i j e => h.injective (he ⟨i,rfl⟩ ⟨j,rfl⟩ e)⟩
   let S (c : Fin d) : Set E := {z | ∃ i, (h i).val.2.1 = c ∧ g i = z}
   refine ⟨S,?_,g,?_⟩
   · intro c
     choose t ht et using fun z : S c => z.property
     constructor
     · refine ⟨⟨fun z => (h (t z)).val.2.2.1,?_⟩,?_⟩
       · intro x y e; apply Subtype.ext; rw [← et x,← et y]; apply congrArg g; apply h.injective; apply ha ⟨_,rfl⟩ ⟨_,rfl⟩; exact Prod.ext ((ht x).trans (ht y).symm) e
       · intro z; rw [← et z]; exact (h (t z)).property.1
     · refine ⟨⟨fun z => (h (t z)).val.2.2.2,?_⟩,?_⟩
       · intro x y e; apply Subtype.ext; rw [← et x,← et y]; apply congrArg g; apply h.injective; apply hb ⟨_,rfl⟩ ⟨_,rfl⟩; exact Prod.ext ((ht x).trans (ht y).symm) e
       · intro z; rw [← et z]; exact (h (t z)).property.2
   · ext z; simp only [Set.mem_range,Set.mem_iUnion]; constructor
     · rintro ⟨i,rfl⟩; exact ⟨_,i,rfl,rfl⟩
     · rintro ⟨_,i,_,e⟩; exact ⟨i,e⟩
