import OMAStatements.S_mo_342792
import Mathlib
open CategoryTheory OMA.S_mo_342792
universe u
private def push {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B] (F : A ⥤ B) (X : A ⥤ Type u) : B ⥤ Type u where
 obj := Fiber F X
 map t := ↾(Quot.map (fun z => ⟨z.1,z.2.1,z.2.2 ≫ t⟩) (by
   intro i j h; cases h with | path p x q => simpa [Category.assoc] using Slide.path (F:=F) (X:=X) p x (q ≫ t)))
 map_id := by intro b; ext z; induction z using Quot.ind with | _ z => rcases z with ⟨a,x,p⟩; change sheet F X a x (p ≫ 𝟙 _) = Quot.mk _ ⟨a,x,p⟩; simp [sheet]
 map_comp := by intro b c d t v; ext z; induction z using Quot.ind with | _ z => rcases z with ⟨a,x,p⟩; change sheet F X a x (p ≫ t ≫ v) = sheet F X a x ((p ≫ t) ≫ v); simp
private def liftP {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B] (F : A ⥤ B) (X : A ⥤ Type u) (Y : B ⥤ Type u) (h : X ⟶ F ⋙ Y) : push F X ⟶ Y where
 app b := ↾(Quot.lift (fun z : Gen F X b => Y.map z.2.2 (h.app _ z.2.1)) (by
   intro i j r; cases r with | path p x q => simp only [Functor.map_comp, types_comp_apply]; exact congrArg (Y.map q) (ConcreteCategory.congr_hom (h.naturality p) x).symm))
 naturality := by intro b c t; ext z; induction z using Quot.ind with | _ z => rcases z with ⟨a,x,p⟩; change Y.map (p ≫ t) _ = Y.map t (Y.map p _); simp
theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
 refine ⟨?_,?_,?_⟩
 · intro A B _ _ F X
   refine ⟨push F X, fun _ => Equiv.refl _, by intros; rfl, ?_⟩
   intro Y h
   refine ⟨liftP F X Y h, ?_, ?_⟩
   · intro a x; change Y.map (𝟙 _) _ = _; simp
   · intro l hl; ext b z; induction z using Quot.ind with | _ z =>
       rcases z with ⟨a,x,p⟩
       have H := ConcreteCategory.congr_hom (l.naturality p) (sheet F X a x (𝟙 _))
       change l.app b (sheet F X a x (𝟙 _ ≫ p)) = Y.map p (l.app _ (sheet F X a x (𝟙 _))) at H
       simp only [Category.id_comp] at H
       exact H.trans (congrArg (Y.map p) (hl a x))
 · intro n k _ _
   refine ⟨Quot.map (k * ·) (by intro a b h; change b = a+n at h; subst b; exact mul_add ..), by intros; rfl, ?_⟩
   intro Y s s0 sadd h he
   have v (j : ℤ) : h (idx n j) = s (k*j) (h (idx n 0)) := by
     have H := he j (idx n 0)
     change h (idx n (0+j)) = _ at H
     simpa using H
   have per : s (k*n) (h (idx n 0)) = h (idx n 0) := by
     rw [← v]; apply congrArg h; symm; apply Quot.sound; change n = 0+n; omega
   refine ⟨Quot.lift (fun j => s j (h (idx n 0))) (by intro a b H; change b = a+k*n at H; rw [H,sadd,per]), ⟨?_,?_⟩, ?_⟩
   · intro t x; induction x using Quot.ind with | _ j => change s (j+t) _ = s t (s j _); rw [add_comm]; exact sadd t j _
   · funext x; induction x using Quot.ind with | _ j => exact (v j).symm
   · intro l hl; funext x; induction x using Quot.ind with | _ j =>
       have H := hl.1 j (idx (k*n) 0)
       have Z := congrFun hl.2 (idx n 0)
       change l (idx _ (k*0)) = _ at Z
       rw [mul_zero] at Z
       change l (idx _ (0+j)) = _ at H
       rw [zero_add,Z] at H; exact H
 · intro Y s s0 sadd y
   refine ⟨fun j => s j y, ⟨s0 y, fun t j => by dsimp; rw [add_comm]; exact sadd t j y⟩, ?_⟩
   intro l hl; funext j; simpa [hl.1] using hl.2 j 0
