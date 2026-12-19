import ReciprocalSums.DescentConditions.CrossDFrob
import ReciprocalSums.DescentCohomology.CTSection

/-! The unramified assertion at the actual local place.  The odd price
is independent of the point and the clock. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {m:ℚ} {j:ℕ}

theorem Depth.uniform_dec {F:Type*} [Field F] [CharZero F] [df:DecidableEq F]
    (hm:Depth (m:C) j) {κ:F→+*C} {f:F→+*F}
    (hf:Lift κ f) {m₀:F} (hd:κ m₀=(m:C)) (he:f m₀=m₀) (P:Points m₀) :
    let φ:=pointHom f he
    Tube.ball (1/2) (pointHom κ hd (((16:ℕ)*price j) • (P+P-φ P))) := by
  have h : df = Classical.typeDecidableEq F := Subsingleton.elim _ _
  subst df
  exact hm.uniform hf hd he P

def strike (j:ℕ) (g:G) (P:Geom (m:k)) : Geom (m:k) :=
  ((16:ℕ)*price j) • (P+P-act (m:k) g P)

theorem Depth.small_strike (hm:Depth (m:C) j) {g:G} (hg:cyclo 2 g)
    {P:Geom (m:k)} (hp:∀σ∈inertia,act (m:k) σ P=P) :
    thin m (strike j g P) := by
  obtain ⟨Q,rfl,_⟩:=lift_invariant hp
  unfold thin strike
  rw [lift_act,←map_add,←map_sub,←map_nsmul,lift_view]
  exact hm.uniform_dec (real_lift hg) (map_ratCast toC m) (map_ratCast (run g) m) Q

theorem strike_base (j:ℕ) (g:G) (P:Points (m:k)) :
    strike j g (base (m:k) P)=((16:ℕ)*price j) • base (m:k) P := by
  rw [strike,act_base,add_sub_cancel_right]

theorem strike_smul (j:ℕ) (g:G) (P:Geom (m:k)) (n:ℕ) :
    strike j g (n • P)=n • strike j g P := by
  have hh (Q:Geom (m:k)) : act (m:k) g (n • Q)=n • act (m:k) g Q :=
    map_nsmul (actHom (m:k) g) _ _
  unfold strike
  rw [hh,←smul_add,←smul_sub,smul_comm]

theorem shift_strike {D:Type} [AddCommGroup D] {t:G→Multiplicative D}
    {V:D→Geom (m:k)} (j:ℕ) (g:G) (h:Shift t V) :
    Shift t (strike j g ∘ V) := by
  intro σ i
  change actHom (m:k) σ (strike j g (V i))=strike j g (V (i+(t σ).toAdd))
  unfold strike
  rw [map_nsmul,map_sub,map_add]
  change ((16:ℕ)*price j) • (act (m:k) σ (V i)+act (m:k) σ (V i)-
    act (m:k) σ (act (m:k) g (V i)))=_
  simp only [h _ _,show i+(t g).toAdd+(t σ).toAdd=i+(t σ).toAdd+(t g).toAdd by abel]

end ReciprocalSums.CrossDyad.Node
