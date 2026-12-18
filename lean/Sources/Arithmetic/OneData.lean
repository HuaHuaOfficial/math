import AstraOneTest
import AstraOneAnti
import AstraInertiaKernel

/-! A single-place tower over the given companion field and the
associated surjective anti-invariant dyadic Galois character. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField IntermediateField AstraFrob AstraQuadraticOrder AstraRay
open scoped Classical Topology

structure OneSide (δ ω : ZI) [h : (base δ).Normal] where
  c : GI
  outside : c ∉ base δ
  involution : c^2=1
  i : ZI
  z : ZI
  i_sq : i^2= -1
  z_sq : z^2=2
  ci : c • i= -i
  g : base δ
  gz : g.val • z= -z
  gi : g.val • i=i
  ψ : base δ →* Dyadic
  cont : Continuous ψ
  kill : ∀ x ∈ Localized (base δ) ω, ψ x=1
  norm : ψ (g*adj _ c g)=Multiplicative.ofAdd 1
  onto : Function.Surjective ψ

variable {K : IntermediateField ℚ AA} [NumberField K]
  {r w : 𝓞 K} {d : ℕ} {δ ω : ZI} [hN : (base δ).Normal]

theorem one_side (hK : Module.finrank ℚ K=2) (hd : d.Prime) (hm : d%8=7)
    (hr : r^2= -(d:𝓞 K)) (hw : 2*w=1+r)
    (he : algebraMap (𝓞 K) ZI r=δ) (hbase : K=fixedField (base δ)) :
    Nonempty (OneSide δ (algebraMap (𝓞 K) ZI w)) := by
  let f := algebraMap (𝓞 K) ZI
  have hδ : δ^2= -(d:ZI) := by rw [←he,←map_pow,hr,map_neg,map_natCast]
  have hω : 2*f w=1+δ := by
    rw [←he,show (2:ZI)=f 2 from (map_ofNat _ _).symm,←map_mul,hw,map_add,map_one]
  have hdiv : (2:ZI) ∣ f w*(1-f w) := by
    simpa only [map_ofNat,map_mul,map_sub,map_one] using map_dvd f (omega_even hm hr hw)
  have hd2 : ¬d ∣ 2 := fun h => not_le_of_gt (by omega : 2<d) (Nat.le_of_dvd (by decide) h)
  obtain ⟨i,hi⟩ := ZI_pow (p:=2) (-1)
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) 2
  obtain ⟨c,hc,hc₂,hci⟩ := outer_conjugator hd hδ hi
  obtain ⟨g,hgi,hgz⟩ := inner_switch hd hd2 hδ hi hz
  have htest := local_test hd hd2 hδ hω hdiv hc hc₂ i z hi hz hci g hgz hgi
  have : CompactSpace (base δ) := isCompact_iff_compactSpace.mp
    ((base δ).isClosed_of_isOpen (base_open δ)).isCompact
  obtain ⟨ψ,hψ,hu,he',hs⟩ := (local_layers hK hd hm hr hw hbase).dyadic
    (local_stable hω) htest
  exact ⟨c,hc,hc₂,i,z,hi,hz,hci,g,hgz,hgi,ψ,hψ,hu,he',hs⟩

namespace OneSide
variable (A : OneSide δ ω)

def character : base δ →* Dyadic := anti A.c A.ψ

theorem continuous_character : Continuous A.character :=
  anti_continuous _ A.cont

theorem surjective_character : Function.Surjective A.character := by
  have : CompactSpace (base δ) := isCompact_iff_compactSpace.mp
    ((base δ).isClosed_of_isOpen (base_open δ)).isCompact
  exact onto_unit A.character A.continuous_character (anti_unit A.norm)

theorem inversion (hr : δ^2= -(d:ZI)) (u : GI) (hu : u ∉ base δ) (x : base δ) :
    A.character (adj _ u x)=(A.character x)⁻¹ :=
  anti_outer A.outside A.involution (fun _ h => outside_mul hr A.outside h) hu x

theorem odd_unramified (x : base δ) (hx : x.val ∈ OddInertia (base δ)) :
    A.character x = 1 := by
  obtain ⟨_,p,_,hp,h⟩ := hx
  have he : A.ψ x=1 := A.kill _ (away_odd hp h ω)
  have hk : A.ψ (adj _ A.c x)=1 := by
    apply A.kill
    change Away ω (A.c*x.val*A.c⁻¹)
    simpa using away_conj (away_odd hp h (A.c⁻¹ • ω)) A.c
  rw [character,anti_apply,he,hk,div_one]

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.one_side
#print axioms G5.AstraOnePlace.OneSide.surjective_character
#print axioms G5.AstraOnePlace.OneSide.inversion
#print axioms G5.AstraOnePlace.OneSide.odd_unramified

