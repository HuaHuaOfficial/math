import ReciprocalSums.PrimeSelection.CrossPBit

/-! One cochain calculation covers both the binary difference and
the genuinely mixed fourth-order Weil cup. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer hiding boundary
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 880000

def correct (χ:Quad ℚ) (h:Γ ℚ→Scalar) (φ:UnitPlane) : UnitPlane :=
  fun g j => φ g j * encode ℚ (bits χ g * h j)

structure Defect (χ:Quad ℚ) (a c:Mark) (φ:UnitPlane) : Prop where
  lc : Loc (fun t:(Γ ℚ)×(Γ ℚ) => φ t.1 t.2)
  mul : ∀ g j k, φ g j * φ (g*j) k =
    actU g (φ j k) * φ g (j*k) * encode ℚ (bits χ g * plane a c j k)
  sq : ∃f:Γ ℚ→Scalar, Loc f ∧ ∀g j, φ g j^2=boundary (fun s=>encode ℚ (f s)) g j
  vanish : ∀ g j, code a g=0 → code c g=0 → code a j=0 → code c j=0 → φ g j=1

variable {χ:Quad ℚ} {a c:Mark} {h:Γ ℚ→Scalar} {φ:UnitPlane}

theorem Governs.compensate (hh:Governs a c h) (χ:Quad ℚ) (g j k:Γ ℚ) :
    encode ℚ (bits χ g*h j) * encode ℚ (bits χ (g*j)*h k) =
      encode ℚ (bits χ j*h k)*encode ℚ (bits χ g*h (j*k))*
        encode ℚ (bits χ g*plane a c j k) := by
  rw [←encode_add,←encode_add,←encode_add]
  apply congrArg (encode ℚ)
  rw [(bits_char χ).2 g (by simp) j (by simp),hh.prod]
  ring

theorem Defect.square (H:Defect χ a c φ) (h:Γ ℚ→Scalar) :
    ∃f:Γ ℚ→Scalar, Loc f ∧ ∀g j, correct χ h φ g j^2=boundary (fun s=>encode ℚ (f s)) g j := by
  obtain ⟨f,hf,e⟩ := H.sq
  exact ⟨f,hf,fun g j => by rw [correct,mul_pow,encode_order,mul_one,e]⟩

theorem Defect.cycle (H:Defect χ a c φ) (hh:Governs a c h) :
    Cycle ⊤ 4 (correct χ h φ) := by
  refine ⟨?_,fun g _ j _ => ⟨?_,fun k _ => ?_⟩⟩
  · intro t
    have hu : Loc (fun t:(Γ ℚ)×(Γ ℚ) => bits χ t.1) := (bits_char χ).1.pre continuous_fst
    have hv : Loc (fun t:(Γ ℚ)×(Γ ℚ) => h t.2) := hh.lc.pre continuous_snd
    filter_upwards [H.lc t,hu t,hv t] with p hp hq hr
    simp only [correct,hp,hq,hr]
  · obtain ⟨f,_,he⟩ := H.square h
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,he,boundary,div_pow,mul_pow,←map_pow,
      encode_order,encode_order,encode_order,map_one,mul_one,div_one]
  · unfold correct
    rw [map_mul,fixed_two (encode_order _),mul_mul_mul_comm,H.mul,hh.compensate,
      mul_mul_mul_comm (_ * _) _ (_ * _),←pow_two,encode_order,mul_one]
    ac_rfl

theorem Defect.core (H:Defect χ a c φ) (hh:Governs a c h) :
    Core (Center.cutGroup χ) (correct χ h φ) := by
  obtain ⟨U,ho,hn,hi,he⟩ := hh.quiet ((Center.cutGroup χ).isClosed_of_isOpen (Center.cut_open χ))
  refine ⟨U,ho,hn,hi,fun g hg j hj => ?_⟩
  obtain ⟨ga,gc,_⟩ := he g hg
  obtain ⟨ja,jc,jh⟩ := he j hj
  rw [correct,H.vanish g.val j.val ga gc ja jc,jh,mul_zero]
  simp [encode]

theorem correct_zero {v:Site} {t:Γ ℚ}
    (hz:∀g:Γ (atSite v), bits χ (twistedRes v t g)=0) :
    Compass.localValue v t (correct χ h φ) = Compass.localValue v t φ := by
  funext g j
  simp only [Compass.localValue,correct,hz,zero_mul,encode,ite_true,mul_one]

theorem Defect.local_formula (H:Defect χ a c φ) (h:Γ ℚ→Scalar)
    {v:Site} (t:Γ ℚ) (ha:∀g:Γ (atSite v),code a (twistedRes v t g)=0)
    (hc:∀g:Γ (atSite v),code c (twistedRes v t g)=0) :
    Compass.localValue v t (correct χ h φ) =
      (fun g j=>encode (atSite v) (bits χ (twistedRes v t g)*h (twistedRes v t j))) := by
  funext g j
  rw [Compass.localValue,correct,H.vanish _ _ (ha g) (hc g) (ha j) (hc j),one_mul,
    encode_map]

end ReciprocalSums.CrossPrime.Govern
