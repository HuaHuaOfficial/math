import ReciprocalSums.CMForms.CMGauss
import ReciprocalSums.QuadraticOrders.OrderGenerator
import Mathlib.Data.Nat.Factorization.Basic

/-! A horizontal CM orbit remembers its discriminant prime.  This uses
the principal turn of the *same* split dyadic prime, with no choice of
a different CM orbit or appeal to reciprocity for a j invariant. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.QuadraticOrders Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]

/-- A norm and characteristic equation, with the non-scalar assertion
proved integrally rather than postulated for the class generator. -/
def Tag (p d : ℕ) (z : K₂) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ a^2+(p:ℤ)*b^2=4*(2:ℤ)^(d*12) ∧
    z^2=(a:K₂)*z-(2:K₂)^(d*12)

def Fingerprint (p : ℕ) (z : K₂) : Prop :=
  ∃ (h : ℕ) (x : ℕ → K₂), 0<h ∧ x 0=z ∧ (∀ i, ‖x i‖=1) ∧
    (∀ i, x (i+1)^2=x i*((x i+48)*x (i+1)+4096)) ∧
    (∀ r, x (h*r)=x 0) ∧
    (∀ r, 0<r → Tag p (h*r) (∏ i ∈ Finset.range (h*r), x i))

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    [Ring.HasFiniteQuotients A] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))

private theorem stamp (hm : p%8=7) {d : ℕ} (hd : 0<d) {w : A}
    (hw : dyadic (1-S.ω)^(d*12) = span {w}) (e : A →+* K₂) :
    Tag p d (e w) := by
  have hp := (Fact.out : p.Prime)
  have hr : (-S.r)^2 = -(p:A) := by simpa using S.root
  have ht : 2*(1-S.ω)=1+ -S.r := by linear_combination -S.half
  have hn : Algebra.norm ℤ w = 2^(d*12) := by
    have he := congrArg absNorm hw
    rw [map_pow,(ReciprocalSums.QuadraticOrders.dyadic_norm hp hm S.root S.half).2,
      absNorm_span_singleton] at he
    rw [←Int.natAbs_of_nonneg (ReciprocalSums.QuadraticOrders.norm_nonneg hp S.root w),
        ←he,Nat.cast_pow,Nat.cast_ofNat]
  have hn₂ : (2:ℤ) ∣ Algebra.norm ℤ w := by
    rw [hn]
    exact dvd_pow_self _ (by omega)
  have ha := primitive_trace hp hm hr ht hw hn₂
  obtain ⟨b,_,_,hb⟩ := ReciprocalSums.QuadraticOrders.coordinates hp S.root w
  refine ⟨Algebra.trace ℤ A w,b,?_,hb.trans (by rw [hn]),?_⟩
  · intro h
    apply ha
    apply (by norm_num : Prime (2:ℤ)).dvd_of_dvd_pow (n:=2)
    rw [h,zero_pow (by decide : 2≠0),mul_zero,add_zero] at hb
    rw [hb]
    exact dvd_mul_of_dvd_right hn₂ _
  have hc := congrArg e (ReciprocalSums.QuadraticOrders.char_eq w)
  simpa only [map_pow,map_sub,map_mul,map_intCast,map_ofNat,hn,Int.cast_pow,Int.cast_ofNat] using hc

private theorem stamped_turn (hm : p%8=7) (I : (Ideal A)⁰)
    (σ : ℂ →+* K₂) (r : ℕ) (hr : 0<r) :
    let h := Fintype.card (ClassGroup A)
    Tag p (h*r) (∏ i ∈ Finset.range (h*r),
      σ (jump o (dyadic (1-S.ω)) (I.val*dyadic (1-S.ω)^i))) := by
  let h := Fintype.card (ClassGroup A)
  have ny : S.y^r ≠ 0 := pow_ne_zero _ (right_ne_zero_of_mul
    (show S.α*S.y≠0 from by rw [S.norm];exact pow_ne_zero _ (by norm_num)))
  have hv : Delta (lattice o (I.val*dyadic (1-S.ω)^(h*r))) ≠ 0 :=
    Delta_ne o (I*(Dyadic.prime (1-S.ω))^(h*r))
  have hs : dyadic (1-S.ω)^(h*r)=span {S.y^r} := by
    rw [pow_mul,show dyadic (1-S.ω)^h=span {S.y} from S.dual,span_singleton_pow]
  have he : (∏ i ∈ Finset.range (h*r),
      jump o (dyadic (1-S.ω)) (I.val*dyadic (1-S.ω)^i)) = (o.i (S.y^r))^12 := by
    rw [telescope,div_eq_iff hv,hs,mul_comm I.val (span {S.y^r}),mul_comm ((o.i (S.y^r))^12)]
    exact (scale_D o (S.y^r) ny I.val).symm
  dsimp only
  rw [← map_prod,he,← map_pow]
  exact stamp S hm (d:=h*r) (Nat.mul_pos Fintype.card_pos hr) (w:=(S.y^r)^12)
    (by rw [pow_mul,hs,span_singleton_pow]) (σ.comp o.i)

include hσ in
theorem jump_marked (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) :
    Fingerprint p (σ (jump o (dyadic (1-S.ω)) I.val)) := by
  let P := Dyadic.prime (1-S.ω)
  let x := fun i : ℕ => σ (jump o (dyadic (1-S.ω)) (I.val*dyadic (1-S.ω)^i))
  refine ⟨Fintype.card (ClassGroup A),x,Fintype.card_pos,by simp [x],
    fun i => h_unit S o hσ hd hm (I*P^i),?_,?_,stamped_turn S o hm I σ⟩
  · intro i
    unfold x
    rw [pow_succ (dyadic (1-S.ω)) i,← mul_assoc I.val]
    exact (next_step S o hd hm (I*P^i)).map σ
  intro r
  unfold x
  rw [pow_zero,mul_one]
  apply congrArg σ
  apply jump_class o _ (I:=I*P^(Fintype.card (ClassGroup A)*r)) (J:=I)
  rw [map_mul,map_pow,pow_mul,pow_card_eq_one,one_pow,mul_one]

include hσ in
theorem back_marked (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) :
    Fingerprint p (σ (back S o I.val)) := by
  rw [back_as_next S o hm]
  exact jump_marked S o hσ hd hm _

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker
