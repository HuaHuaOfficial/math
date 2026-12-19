import ReciprocalSums.LocalFields.OneDetected

/-! The resulting character is a concrete continuous quotient of the
same cut group used by the companion and the auxiliary matrix family. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField IntermediateField Ideal ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open scoped Classical Topology

def Visible (H : Subgroup GI) (S : Finset ℕ) (θ : H →* Dyadic) : Prop :=
  Continuous θ ∧ Function.Surjective θ ∧
  (∀ u : GI, u∉H → ∀ g h : H, h.val=u*g.val*u⁻¹ → θ h=(θ g)⁻¹) ∧
  (∀ g : H, g.val∈OddInertia H → θ g=1) ∧
  (∀ Q : Ideal ZI, ∀ [Q.IsPrime] [CharP (ZI ⧸ Q) 2],
    Function.Surjective (θ.comp (localInertia Q H).subtype)) ∧
  (∀ q ∈ S,
    (∀ g : GI, AbsoluteFrob q g → g∈H) ∧
    (∀ g : H, AbsoluteFrob q g.val → shave 2 (θ g)≠1 ∧ θ g≠1) ∧
    (∃ g : H, AbsoluteFrob q g.val ∧ θ g≠1))

variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}
  {δ ω y : ZI} {a b : ℤ}

theorem OneSide.visible [hn : (base δ).Normal] (A : OneSide δ ω)
    (P : PrimaryPair d a b δ ω y)
    (hs : ∀ q ∈ S, q.Prime ∧ ¬q∣2 ∧ q∣d+1 ∧ Opposed q a b) :
    Visible (base δ) S A.character := by
  refine ⟨A.continuous_character,A.surjective_character,?_,A.odd_unramified,
    fun Q _ _ => A.dyadic_onto P.prime P.mod8 P.root P.omega Q,?_⟩
  · intro u hu g h hh
    rw [show h=adj _ u g from Subtype.ext hh,A.inversion P.root u hu]
  intro q hq
  obtain ⟨hp,ho,hd,h⟩ := hs q hq
  let : Fact q.Prime := ⟨hp⟩
  exact A.detected P ho hd h

theorem visible_cut (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ)
    (hd : d.Prime) (hm : d%16=7) (h7 : 7<d)
    (ha : a^2-2*b^2= -(d:ℤ)) (hb : 0<b)
    (ha4 : a ≡ 1 [ZMOD 4]) (hb4 : b ≡ 0 [ZMOD 4])
    (hs : ∀ q ∈ S, q.Prime ∧ ¬q∣2 ∧ q<d ∧ q∣d+1 ∧ Opposed q a b) :
    CutMatrix s hχ S ∧ ∃ θ : cutGroup χ →* Dyadic, Visible (cutGroup χ) S θ := by
  have ht : ∀ q ∈ S, Tested d q := by
    intro q hq
    obtain ⟨hp,ho,hqd,-⟩ := hs q hq
    exact ⟨hp,ho,hqd.ne⟩
  have hM := cut_auxiliary s hχ hd hm h7 ht
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨r,w,hr,hw,hbase,h⟩ := hM
  refine ⟨⟨r,w,hr,hw,hbase,h.matrix⟩,?_⟩
  let f := algebraMap (𝓞 (cutField χ)) ZI
  have he : (f r)^2= -(d:ZI) := by rw [←map_pow,hr,map_neg,map_natCast]
  have hw' : 2*f w=1+f r := by
    rw [show (2:ZI)=f 2 from (map_ofNat _ _).symm,←map_mul,hw,map_add,map_one]
  have hn := base_normal he
  have hm' : d%8=7 := by omega
  obtain ⟨A⟩ := one_side (δ:=f r) (cut_degree hχ) hd hm' hr hw rfl (by
    change cutField χ = fixedField (base (f r))
    rw [show base (f r)=cutGroup χ from hbase])
  obtain ⟨y,P⟩ := PrimaryPair.exists_pair hd hm' he hw' ha hb ha4 hb4
  rw [←show base (f r)=cutGroup χ from hbase]
  refine ⟨A.character,A.visible P ?_⟩
  intro q hq
  obtain ⟨hp,ho,_,h'⟩ := hs q hq
  exact ⟨hp,ho,h'⟩

end ReciprocalSums.OnePlace
