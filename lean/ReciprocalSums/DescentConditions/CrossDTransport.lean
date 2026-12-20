import ReciprocalSums.GaloisActions.CrossGOddTurn
import ReciprocalSums.DescentConditions.CrossDShear

/-! The action on the scaled axes includes the actual square-root
character of the first root, not just its stabilizer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.CrossPrime.Triad.FixedOdd
open ReciprocalSums.TateModule ReciprocalSums.Shear WeierstrassCurve
open ReciprocalSums.Selmer (Γ Ω ι emb_zero sign sign_one sign_neg_one sign_mul sign_inj cuts_exists)
open scoped Classical

section
variable {M N:Type} [AddCommGroup M] [AddCommGroup N] (f:M≃+N)

def imageTower (U:ReciprocalSums.TateModule.Tower M) : ReciprocalSums.TateModule.Tower N where
  point n := f (U.point n)
  origin := by rw [U.origin,map_zero]
  step n := by rw [←map_add,U.step]

theorem imageFrame {x y:M} (F:ReciprocalSums.Shear.Frame x y) : ReciprocalSums.Shear.Frame (f x) (f y):=by
  refine ⟨?_,by rw [←map_add,F.p2,map_zero],by rw [←map_add,F.q2,map_zero],
    fun e=>F.pn (f.injective (e.trans (map_zero f).symm)),
    fun e=>F.qn (f.injective (e.trans (map_zero f).symm)),f.injective.ne F.ne,?_⟩
  · intro z
    obtain ⟨w,hw⟩:=F.half (f.symm z)
    exact ⟨f w,by rw [←map_add,hw,f.apply_symm_apply]⟩
  intro z hz
  obtain ⟨w,rfl⟩:=f.surjective z
  rw [←map_add] at hz
  rcases F.all w (f.injective (hz.trans (map_zero f).symm)) with h|h|h|h
  · exact Or.inl (by rw [h,map_zero])
  · exact Or.inr (Or.inl (congrArg f h))
  · exact Or.inr (Or.inr (Or.inl (congrArg f h)))
  · exact Or.inr (Or.inr (Or.inr (by rw [h,map_add])))

def imageAxes (U:Axes M) : Axes N :=
  ⟨imageTower f U.P,imageTower f U.Q,imageFrame f U.span⟩
end

private theorem negative_some {F:Type} [Field F] {a b x y x' y':F}
    {h:(E a b).Nonsingular x y} {h':(E a b).Nonsingular x' y'}
    (he:x=x' ∧ y= -y') :
    (.some x y h : Points a b) = -(.some x' y' h' : Points a b) := by
  rw [Affine.Point.neg_some,Affine.Point.some.injEq,Triad.neg_y]
  exact he

variable {p:ℕ} [Fact p.Prime] {α β m:ℚ_[p]}
    {u:Ω ℚ_[p]} (hu:u≠0) (ha:u^2=ι ℚ_[p] α) (hb:ι ℚ_[p] α*ι ℚ_[p] m=ι ℚ_[p] β)
local notation "Z" => PadicAlgCl p

theorem turn_signed (g:Γ ℚ_[p]) {ε:ℤˣ} (he:g u=sign Z ε*u) (P:ReciprocalSums.Selmer.Geom m) :
    G5.CTSk.act (stable α β) g (Disk.turn hu ha hb P) =
      (ε:ℤ) • Disk.turn hu ha hb (ReciprocalSums.Selmer.act m g P) := by
  rcases Int.units_eq_one_or ε with rfl|rfl
  · rw [sign_one,one_mul] at he
    rw [Units.val_one,one_smul]
    exact Odd.turn_action hu ha hb g he P
  rw [sign_neg_one,neg_one_mul] at he
  rw [show ((-1:ℤˣ):ℤ)= -1 by rfl,neg_one_smul]
  cases P with
  | zero =>
    change (0:Geom α β)= -0
    rw [neg_zero]
  | some x y h =>
    refine negative_some ?_
    change g (u^2*x)=u^2*g x ∧ g (u^3*y)= -(u^3*g y)
    simp only [map_mul,map_pow,he]
    constructor <;> ring

theorem turn_axis {D:ℚ_[p]} (hD:D≠0) {x:Z} (hx:x^2=ι ℚ_[p] D)
    {g:Γ ℚ_[p]} {σ:ℤˣ} (hs:g (u*x)=sign Z σ*(u*x)) {P:ReciprocalSums.Selmer.Geom m}
    (hp:∀ε:ℤˣ,g x=sign Z ε*x→ReciprocalSums.Selmer.act m g P=(ε:ℤ) • P) :
    G5.CTSk.act (stable α β) g (Disk.turn hu ha hb P) =
      (σ:ℤ) • Disk.turn hu ha hb P := by
  have hα:α≠0:=by
    intro h
    rw [h,map_zero] at ha
    exact pow_ne_zero 2 hu ha
  have hn:x≠0:=by
    intro h
    rw [h,zero_pow (by decide:2≠0)] at hx
    exact emb_zero hD hx.symm
  obtain ⟨χ,hχ⟩:=cuts_exists hα
  obtain ⟨ψ,hψ⟩:=cuts_exists hD
  have he:χ g*ψ g=σ:=by
    apply sign_inj Z
    apply mul_right_cancel₀ (mul_ne_zero hu hn)
    rw [←hs,map_mul,hχ.action ha,hψ.action hx,sign_mul]
    ring
  rw [turn_signed hu ha hb g (hχ.action ha g),hp _ (hψ.action hx g),map_zsmul,smul_smul,
    ←Units.val_mul,he]

end ReciprocalSums.CrossPrime.Triad.FixedOdd
end
