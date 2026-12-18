import DotsCrossKPrimary
import DotsCrossKSel
import DotsCrossKKummer

/-! A genuine order-four obstruction. The representative is first corrected
by a primary boundary, so it is killed by four *as a cocycle*. Its double
then has its original two square classes, not just a lift modulo Sha. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk DotsCurve.Center AddCommGroup
open AstraSelmer (ι emb_zero character cuts_character)
open scoped Classical

variable {α β : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
include ha hb hab

theorem four_rep (z : SelInf α β) (hz : (4:ℕ) • z = 0) :
    ∃ f : (diagram α β).cycles, (4:ℕ) • f.val = 0 ∧ (diagram α β).cls f = z := by
  let D := diagram α β
  obtain ⟨f,rfl⟩ := D.cls_surj z
  change (4:ℕ) • D.cls f=0 at hz
  rw [← map_nsmul] at hz
  obtain ⟨P,hp,hP⟩ := (D.cls_zero _).mp hz
  have hdiv (Q : D.A) : ∃ R : D.A, R+R = Q :=
    halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) Q
  obtain ⟨R,hR⟩ := hdiv P
  obtain ⟨Q,hQ⟩ := hdiv R
  have hd : (4:ℕ) • Q = P := by
    rw [show (4:ℕ)=2*2 by decide,mul_smul,two_nsmul Q,hQ,two_nsmul,hR]
  have hq : Q ∈ primaryComponent D.A 2 := by
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp hp
    apply mem_primaryComponent.mpr
    refine ⟨n+2,?_⟩
    rw [pow_add,mul_smul,show (2:ℕ)^2=4 by decide,hd,hn]
  let u : D.cycles := ⟨D.diff Q,D.diff_cycle hq⟩
  have hu : D.cls u = 0 := (D.cls_zero u).mpr ⟨Q,hq,rfl⟩
  have he : (4:ℕ) • u = (4:ℕ) • f := by
    apply Subtype.ext
    change (4:ℕ) • D.diff Q = _
    rw [← map_nsmul,hd,hP]
  refine ⟨f-u,?_,?_⟩
  · exact congrArg Subtype.val (show (4:ℕ) • (f-u)=0 by rw [smul_sub,he,sub_self])
  change D.cls (f-u) = D.cls f
  rw [map_sub,hu,sub_zero]

theorem no_four (test : ∀ f : (diagram α β).cycles, (4:ℕ) • f.val=0 →
    ∃ Q : Geom α β, Q ∈ primaryComponent (Geom α β) 2 ∧
      (diagram α β).diff Q = (2:ℕ) • f.val) (z : SelInf α β) :
    (2:ℕ) • z = 0 := by
  have hs (y : SelInf α β) (hy : (4:ℕ) • y=0) : (2:ℕ) • y=0 := by
    obtain ⟨f,hf,rfl⟩ := four_rep ha hb hab y hy
    rw [← map_nsmul]
    exact ((diagram α β).cls_zero _).mpr (test f hf)
  obtain ⟨n,hn⟩ := (diagram α β).primary z
  induction n generalizing z with
  | zero => rw [pow_zero,one_smul] at hn; rw [hn,smul_zero]
  | succ n ih =>
    rw [pow_succ,mul_smul] at hn
    apply hs
    rw [show (4:ℕ)=2*2 by decide,mul_smul]
    exact ih _ hn

theorem lift_reading (f : (diagram α β).cycles) (h4 : (4:ℕ) • f.val=0) :
    ∃ (x y : ℚ) (hh : EveryChart α β x y), (2:ℕ) • f.val =
      (signZ ha hb hab (character (Units.mk0 x hh.nx),character (Units.mk0 y hh.ny))).val := by
  let u := (2:ℕ) • f
  let g : torsionZ (tri α β) 2 := ⟨integral α β u,by
    change (2:ℕ) • integral α β ((2:ℕ) • f)=0
    rw [←map_nsmul,←mul_smul,show (2:ℕ)*2=4 by decide,
      show (4:ℕ) • f=0 from Subtype.ext h4,map_zero]⟩
  have hs : torsionClass (tri α β) 2 g ∈ sel (tri α β) 2 :=
    (genuine_local (integral α β u)).mp u.property.2.2.2
  obtain ⟨x,y,hh,he⟩ := ticket_surj ha hb hab ⟨_,hs⟩
  have he' := congrArg Subtype.val he
  rw [ticket_val] at he'
  have he'' : z2 ha hb hab (character (Units.mk0 x hh.nx),character (Units.mk0 y hh.ny)) = g :=
    class_injective ha hb hab he'
  exact ⟨x,y,hh,congrArg (fun w : torsionZ (tri α β) 2 => w.val.val) he''.symm⟩

theorem lift_trivial {x y : ℚ} (hh : EveryChart α β x y)
    (P : Points α β) (hP : P+P=0) (hr : Represents P x y) :
    ∃ Q : Geom α β, Q ∈ primaryComponent (Geom α β) 2 ∧
      (diagram α β).diff Q =
      (signZ ha hb hab (character (Units.mk0 x hh.nx),character (Units.mk0 y hh.ny))).val := by
  obtain ⟨Q,hQ⟩ := halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) (base P)
  have ht := (represents_iff ha hb hab (cuts_character (Units.mk0 x hh.nx))
    (cuts_character (Units.mk0 y hh.ny)) hQ).mp hr
  refine ⟨Q,mem_primaryComponent.mpr ⟨2,?_⟩,funext fun σ => ?_⟩
  · rw [pow_two,mul_smul,two_nsmul Q,hQ,two_nsmul,←base_add,hP]
    rfl
  change act (stable α β) σ Q-Q=_
  rw [ht,add_sub_cancel_left]
  rfl

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.four_rep
#print axioms DotsLift.CrossPrime.Triad.no_four
#print axioms DotsLift.CrossPrime.Triad.lift_reading
#print axioms DotsLift.CrossPrime.Triad.lift_trivial
