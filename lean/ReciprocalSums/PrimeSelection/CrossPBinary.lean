import ReciprocalSums.PrimeSelection.CrossPQuiet
import ReciprocalSums.Descent.QuadraticForms.Global
import ReciprocalSums.TameSymbols.Radical

/-! The *same* bit witnessing the single obstruction in all residual
directions.  We reduce over the imaginary quadratic cut rather than
using reciprocity over arbitrary coefficient fields as a hypothesis. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

def BinaryCore (H : Subgroup G) (z : Function2) : Prop :=
  ∃U:Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
    ∀g∈U,∀j∈U,z g.val j.val=0

def localCut (H : Subgroup G) (z : Function2) (v : Site) (t : G) : Prop :=
  SplitOn (H.comap (twistedRes v t).toMonoidHom)
    (fun g j => z (twistedRes v t g) (twistedRes v t j))

def localZero (z : Function2) (v : Site) (t : G) : Prop :=
  SplitOn ⊤ (fun g j => z (twistedRes v t g) (twistedRes v t j))

variable {a c : Mark} {χ : Quad ℚ} {d : ℚ} {z : Function2}

theorem localZero.at_cut {v : Site} {t : G} (h : localZero z v t) (H : Subgroup G) :
    localCut H z v t := by
  obtain ⟨b,hl,he⟩ := h
  exact ⟨b,hl,fun g _ j _ => he g (by simp) j (by simp)⟩

theorem localZero.adjusted {v : Site} {t : G} {b : G → Scalar} (hb : Loc b) :
    localZero (adjust z b) v t ↔ localZero z v t := by
  let f := twistedRes v t
  constructor
  · rintro ⟨m,hm,he⟩
    refine ⟨fun g => m g+b (f g),?_,?_⟩
    · intro g
      filter_upwards [hm g,hb.pre f.continuous g] with j u w
      exact congrArg₂ (· + ·) u w
    intro g _ j _
    have e : adjust z b (f g) (f j)=m g+m j-m (g*j) := he _ (by simp) _ (by simp)
    unfold adjust at e
    change z (f g) (f j)=m g+b (f g)+(m j+b (f j))-(m (g*j)+b (f (g*j)))
    rw [map_mul]
    linear_combination e
  rintro ⟨m,hm,he⟩
  refine ⟨fun g => m g-b (f g),?_,?_⟩
  · intro g
    filter_upwards [hm g,hb.pre f.continuous g] with j u w
    exact congrArg₂ (· - ·) u w
  intro g _ j _
  change adjust z b (f g) (f j)=m g-b (f g)+(m j-b (f j))-(m (g*j)-b (f (g*j)))
  have e : z (f g) (f j)=m g+m j-m (g*j) := he _ (by simp) _ (by simp)
  rw [adjust,e,map_mul]
  ring

theorem plane_class (a c : Mark) : ClassOn ⊤ (plane a c) := by
  constructor
  · intro z
    have he : Loc (fun u:G×G => code c u.1) := (code_loc c).pre continuous_fst
    have hf : Loc (fun u:G×G => code a u.2) := (code_loc a).pre continuous_snd
    filter_upwards [he z,hf z] with w h k
    exact congrArg₂ br h k
  intro g _ j _ k _
  unfold plane
  rw [code_mul,code_mul,br_left,br_right]
  abel

theorem recover_negative (hd : d<0) (hχ : Cuts d χ)
    (hc : ClassOn ⊤ z) (hu : BinaryCore (Center.cutGroup χ) z)
    (hl : ∀ v t, localCut (Center.cutGroup χ) z v t) :
    ∃ (x : ℚ) (ψ : Quad ℚ) (b : G → Scalar), Cuts x ψ ∧ Loc b ∧
      adjust z b=Cup (bits χ) (bits ψ) := by
  have hs : SplitOn (Center.cutGroup χ) z :=
    binary_hasse hd hχ 1 z hc.1 (hc.on_subgroup le_top).2 hu (fun v t _ => hl v t)
  have hq : IsBit ⊤ (bits χ) := bits_char χ
  have he : cut hq=Center.cutGroup χ := by
    ext g
    change (g∈(⊤:Subgroup G) ∧ bits χ g=0) ↔ χ g=1
    simp [bits]
  rw [←he] at hs
  have hex : ∃g:G, bits χ g=1 := by
    by_contra! h
    have h₁ : χ=1 := by
      apply ContinuousMonoidHom.ext
      intro g
      have hg := (bit_dichotomy (bits χ g)).resolve_right (h g)
      simpa [bits] using hg
    have hx := (hχ.eq_iff cuts_one).mp h₁
    rw [div_one] at hx
    obtain ⟨y,hy⟩ := hx
    exact hd.not_ge (by rw [hy];exact mul_self_nonneg y)
  obtain ⟨s,hs₁⟩ := hex
  obtain ⟨b,hb,e⟩ := hs
  have hw := ClassOn.extend_lc hq s hc hb
  have hv := hc.change hw
  obtain ⟨hr,heq⟩ := ClassOn.single_symbol hq (Subgroup.mem_top s) hs₁ hv
    (fun _ hσ _ hτ => ClassOn.adjust_zero hq (Subgroup.mem_top s) hs₁ hc e hσ hτ)
  obtain ⟨w,hw'⟩ := bits_class hr
  obtain ⟨x,hx⟩ := character_surjective (squareEquiv ℚ w)
  refine ⟨x,squareEquiv ℚ w,_,hx,hw,?_⟩
  funext g j
  rw [heq g (by simp) j (by simp)]
  unfold Cup
  rw [hw']

end ReciprocalSums.CrossPrime.Govern
