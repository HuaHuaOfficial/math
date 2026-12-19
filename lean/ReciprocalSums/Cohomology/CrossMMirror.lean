import ReciprocalSums.GaloisActions.CrossGInvoice
import ReciprocalSums.DescentConditions.CrossDChord
import ReciprocalSums.GaloisActions.CrossGStrand
import ReciprocalSums.LevelStructures.CrossKDSource
import ReciprocalSums.PrincipalSeries.Steady

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects return_inside cross_gauge damping damping_ne pay_slot)
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave Hand)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m₀ m₁:ℚ} {I:Type} [AddCommGroup I] {e n r:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k₂} {a₀ b₀ b₂:Γ ℚ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {η:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height r)}
    {S:Finset ℕ} {j:cutGroup χ} {b:Γ ℚ→I} {s:G₂→I}

theorem cross_orient (hb : Motion (cutGroup χ) b) (hanti : Reflects χ b)
    (hs : χ b₀ ≠ χ b₂)
    {P D : I → Geom m₀ m₁} (hd : ∀l,(2:ℕ)^e • D l=P l)
    (hp : ∀g∈cutGroup χ,∀l,G5.CTSk.act (stable m₀ m₁) g (P l)=P (l+b g)) :
    Thread (cutGroup χ) (-b) e (shiftedPair m₀ m₁ (-b) (orient m₀ m₁ b₂ b₀ D)) := by
  let t := b₂⁻¹*b₀
  have hti : t⁻¹ ∉ cutGroup χ := by
    intro he
    change χ ((b₂⁻¹*b₀)⁻¹) = 1 at he
    rw [map_inv,inv_eq_one,map_mul,map_inv,inv_mul_eq_one] at he
    exact hs he.symm
  refine pair_thread hb.backwards _ fun g hg l => ?_
  have hh : t⁻¹*g*(t⁻¹)⁻¹ ∈ cutGroup χ := by
    change χ (t⁻¹*g*(t⁻¹)⁻¹)=1
    rw [map_mul,map_mul,map_inv χ (t⁻¹),show χ g=1 from hg,mul_one,mul_inv_cancel]
  change G5.CTSk.act (stable m₀ m₁) g ((2:ℕ)^e • G5.CTSk.actHom (stable m₀ m₁) t (D (-(l+ -b g)))) =
    (2:ℕ)^e • G5.CTSk.actHom (stable m₀ m₁) t (D (-l))
  rw [←map_nsmul,←map_nsmul,hd,hd]
  change G5.CTSk.act (stable m₀ m₁) g (G5.CTSk.act (stable m₀ m₁) t _) = G5.CTSk.act (stable m₀ m₁) t _
  rw [←G5.CTSk.act_mul,show g*t=t*(t⁻¹*g*(t⁻¹)⁻¹) by group,G5.CTSk.act_mul,hp _ hh,hanti _ hti _ hg]
  rw [show -(l + -b g) + -b g = -l by abel]


theorem same_table (he : ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha : Aligned i F a₀)
    (hb : Aligned i F' b₂) (hF : F ≠ F') (hs : χ b₀=χ a₀)
    (hmv : Motion (cutGroup χ) b) (hanti : Reflects χ b)
    (hg : b ∘ twistedRes dyad a₀⁻¹=s)
    {P D : I → Geom m₀ m₁} (hd : ∀l,(2:ℕ)^e • D l=P l)
    (hp : ∀g∈cutGroup χ,∀l,G5.CTSk.act (stable m₀ m₁) g (P l)=P (l+b g)) :
    ∃ X:Γ ℚ→I→Geom m₀ m₁, Thread (cutGroup χ) (-b) e X ∧ Hand (-s) ∧
      b ∘ twistedRes dyad b₂⁻¹ = -s ∧
      ∃Y:Duo.Board (m₀:k₂) (m₁:k₂) (-s) e,
        (∀l,(2:ℕ)^e • Y.val l=branchAt m₀ m₁ b₀ (P (-l))) ∧
        (∀g l, Triad.place m₀ m₁ dyad b₂⁻¹ (X (twistedRes dyad b₂⁻¹ g) l) =
          Duo.shifted (m₀:k₂) (m₁:k₂) (-s) Y.val g l) := by
  have hG := cross_gauge he ha hb hF hanti hg
  have hT := cross_orient hmv hanti (fun h => ha.sign hb hF (hs.symm.trans h) : χ b₀ ≠ χ b₂) hd hp
  have h' (g:G₂) : (-b) (twistedRes dyad b₂⁻¹ g) + (-s) g = 0 := by
    change -(b ∘ twistedRes dyad b₂⁻¹) g + (-s) g = 0
    rw [hG,neg_add_cancel]
  have hp' := pair_place (α:=m₀) (β:=m₁) b₂ b₀ D h'
  have hnear := hT.at_place dyad b₂⁻¹
  rw [hp'] at hnear
  refine ⟨_,hT,hmv.as_hand he hb hG,hG,⟨_,fun g j => hnear.apt g (return_inside he hb g) j⟩,?_,?_⟩
  · intro j
    change (2:ℕ)^e • branchAt m₀ m₁ b₀ (D (-j))=_
    rw [←map_nsmul,hd]
  · exact fun g j => congrFun (congrFun hp' g) j

end ReciprocalSums.CrossPrime.Triad.Braid
end


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.DescentCohomology.Braid (Motion Reflects cross_gauge damping damping_ne pay_slot)
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave Hand Exact)
open ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m₀ m₁:ℚ} {I J V:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing V] [Algebra O V] {e:ℕ} {b:Γ ℚ→I} {s:G₂→I}
    (M:Dial J V) (a:I→V) {X:Γ ℚ→I→Geom m₀ m₁} (hX:Thread (cutGroup χ) (-b) e X)

def cellAt (v:V) (y:Cap (Geom m₀ m₁) e) : V →+ Geom m₀ m₁ :=
  (layer (Geom m₀ m₁) e).subtype.comp (AddMonoidHom.mk' (fun t:V => M.coeff (t*v) • y)
    (fun x z => by rw [add_mul,map_add,add_smul]))

theorem cellAt_apply (v:V) (y:Cap (Geom m₀ m₁) e) (t:V) :
    cellAt M v y t = (PadicInt.toZModPow e (M.coeff (t*v))).val • y.val := by
  change (layer (Geom m₀ m₁) e).subtype (M.coeff (t*v) • y) = _
  rw [act_cap,map_nsmul]
  rfl

theorem cellAt_cap (v:V) (y:Cap (Geom m₀ m₁) e) (t:V) :
    (2:ℕ)^e • cellAt M v y t = 0 := by
  rw [cellAt_apply,smul_comm,show (2:ℕ)^e • y.val = 0 from y.property,smul_zero]

def mirrorLedger (c:V) (g:cutGroup χ) : V →+ Geom m₀ m₁ :=
  ∑ j:I, cellAt M (c*a j) (⟨X g.val j,hX.apt _ g.property j⟩:Cap (Geom m₀ m₁) e)

theorem mirrorLedger_apply (c:V) (g:cutGroup χ) (t:V) :
    mirrorLedger M a hX c g t = ∑ j:I, (PadicInt.toZModPow e (M.coeff (t*(c*a j)))).val • X g.val j := by
  simp only [mirrorLedger,Dial.apply_sum_hom,cellAt_apply]

theorem mirrorLedger_cap (c:V) (g:cutGroup χ) (t:V) :
    (2:ℕ)^e • mirrorLedger M a hX c g t = 0 := by
  simp only [mirrorLedger,Dial.apply_sum_hom,Finset.smul_sum,cellAt_cap,Finset.sum_const_zero]

theorem mirrorLedger_near (c:V) (t:V) : Loc (fun g:cutGroup χ => mirrorLedger M a hX c g t) := by
  intro g
  have hl (j:I) : ∀ᶠ h:cutGroup χ in 𝓝 g, X h.val j = X g.val j :=
    (hX.near j).pre continuous_subtype_val g
  filter_upwards [eventually_all.mpr hl] with y hy
  simp only [mirrorLedger_apply,hy]

theorem mirrorLedger_scale (c:V) (g:cutGroup χ) (t:V) : mirrorLedger M a hX c g t = mirrorLedger M a hX 1 g (c*t) := by
  simp only [mirrorLedger_apply,one_mul,←mul_assoc,mul_comm t c]

theorem cellAt_equal (t t' v:V) (y:Cap (Geom m₀ m₁) e) (h:(2:V)^e ∣ t*v-t') :
    cellAt M v y t = cellAt M 1 y t' := by
  have he : cellAt M 1 y (t*v) = cellAt M 1 y t' :=
    Triad.Weave.vanish_difference _ (cellAt_cap M 1 y) h
  rw [←he]
  simp only [cellAt_apply,mul_one]

theorem mirrorLedger_law (ha:Wave e a) (c:V) (g h:cutGroup χ) (t:V) :
    mirrorLedger M a hX c (g*h) t = mirrorLedger M a hX c g t +
      G5.CTSk.act (stable m₀ m₁) g.val (mirrorLedger M a hX c h (a (b g.val)*t)) := by
  rw [mirrorLedger_apply,mirrorLedger_apply,mirrorLedger_apply]
  change (∑ j:I, (PadicInt.toZModPow e (M.coeff (t*(c*a j)))).val • X (g.val*h.val) j) =
    _ + G5.CTSk.actHom (stable m₀ m₁) g.val _
  simp only [hX.law _ g.property _ h.property,smul_add,Finset.sum_add_distrib]
  rw [add_comm]
  refine congrArg (_ + ·) ?_
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (-b g.val))]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_nsmul]
  let z : Cap (Geom m₀ m₁) e := ⟨X h.val (j + -b g.val),hX.apt _ h.property _⟩
  have he := cellAt_equal M (a (b g.val)*t) (t*(c*a j)) (c*a (j + -b g.val)) z (by
    have hv := dvd_mul_of_dvd_left (dvd_neg.mpr (ha.shift (j + -b g.val) (b g.val))) (t*c)
    rw [show j + -b g.val + b g.val = j by abel] at hv
    convert hv using 1
    ring)
  simp only [cellAt_apply,mul_one] at he
  have he' := congrArg (G5.CTSk.actHom (stable m₀ m₁) g.val) he.symm
  rw [map_nsmul,map_nsmul] at he'
  exact he'

theorem mirrorLedger_local (c:V) (d:Γ ℚ) (Y:Duo.Board (m₀:k₂) (m₁:k₂) s e)
    (h : ∀g l, Triad.place m₀ m₁ dyad d (X (twistedRes dyad d g) l) =
          Duo.shifted (m₀:k₂) (m₁:k₂) s Y.val g l)
    (g:G₂) (hg:twistedRes dyad d g∈cutGroup χ) (t:V) :
    Triad.place m₀ m₁ dyad d (mirrorLedger M a hX c ⟨_,hg⟩ t) = (Duo.Dial.source M a c Y g t).val := by
  rw [Duo.Dial.source_value M,mirrorLedger_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_nsmul]
  exact congrArg (fun v:Geom (m₀:k₂) (m₁:k₂) => (PadicInt.toZModPow e (M.coeff (t * (c * a j)))).val • v) (h g j)


end ReciprocalSums.CrossPrime.Triad.Braid
end
