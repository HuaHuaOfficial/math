import ReciprocalSums.LocalEstimates.Tracks
import ReciprocalSums.LocalEstimates.Fresh
import ReciprocalSums.Descent.Norms.Orbit
import ReciprocalSums.Descent.QuadraticPairs.Port

/-! # Labelled, simultaneous old Euler divisibility

For every old place the two labels are a_q and c * a_q. The automorphism
at q is not chosen afresh when passing to the second label. The labels
and the opposite-switch c are chosen once before the height tends to
infinity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
open Solving
variable {J₀:Type} {sm:Sample K ε m} {c₀':Oˣ}

open ReciprocalSums.DescentCohomology.Tame Hinge PrincipalTest Hilbert ReciprocalSums.WeilPairing.FixedOdd
open scoped Pointwise
variable {S:Finset ℕ} {f g:cutGroup χ}
    {φ:∀i,(cutField χ).fixingSubgroup→*Digit (height (r₀ i))}
    {M M':Model} {V:ℂ→+Points (m:ℂ)} {c₁:ℂ} {euler:ℕ→ℤ}
    {hd:1<d} {hN:1<N}


def AlignedHits (X:WithEis W p N q) (ιc:AA→+*ℂ) (χ:Quad ℚ) (d:ℕ) : Prop :=
  ∀l∈tame d,∀[Fact l.Prime],∀v:Γ ℚ_[l],FixedFrob l v→
    ∃a:GI,∃ha:atVertex l a v∈cutGroup χ,
      ∀k:ℕ,0<k→¬l∣k→Hits ιc X.o k ⟨atVertex l a v,ha⟩ (twig X.πN l)

theorem AlignedHits.labels (hh:AlignedHits X ιc χ d)
    (hχ:Cuts (-(p:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ) (he:S=tame d)
    (ha:AgainstAll (r₀:=r₀) η φ U₀) :
    ∃f g:ℕ→cutGroup χ,Labelled χ S f g ∧
      (∀l∈tame d,∀k:ℕ,0<k→¬l∣k→Hits ιc X.o k (g l) (twig X.πN l)) ∧
      ∀ᶠ i in U₀,∀u:Oˣ,∀n:ℕ,∀l,trimAt u θ (η i) n (f l)= -trimAt u θ (η i) n (g l):=by
  subst S
  let _:=cut_number_field hχ
  have hK:(cutField χ).fixingSubgroup.index=2:=by
    rw [←IntermediateField.finrank_eq_fixingSubgroup_index]
    exact cut_degree hχ
  obtain ⟨c,hc⟩:=ReciprocalSums.DescentCohomology.Stage.two_sides hK
  rw [cut_fixing] at hc
  have h₀:∀l:ℕ,∃g:cutGroup χ,l∈tame d→
      (∀k:ℕ,0<k→¬l∣k→Hits ιc X.o k g (twig X.πN l)) ∧
      (∀[Fact l.Prime],∃(v:Γ ℚ_[l]) (a:GI), FixedFrob l v ∧ g.val=atVertex l a v):=by
    intro l
    by_cases hl:l∈tame d
    · letI:Fact l.Prime:=⟨(tame_prime hl).1⟩
      obtain ⟨v,hv⟩:=common_frob l
      obtain ⟨a,ha',hH⟩:=hh l hl v hv
      exact ⟨⟨atVertex l a v,ha'⟩,fun _=>⟨hH,by intro inst;exact ⟨v,a,hv,rfl⟩⟩⟩
    · exact ⟨1,fun h=>False.elim (hl h)⟩
  choose g hg using h₀
  let f:ℕ→cutGroup χ:=fun l=>⟨c*(g l).val*c⁻¹,by
    change χ (c*(g l).val*c⁻¹)=1
    rw [map_mul,map_mul,show χ (g l).val=1 from (g l).property,map_inv,mul_one,mul_inv_cancel]⟩
  refine ⟨f,g,⟨c⁻¹,fun h=>hc (by simpa using (cutGroup χ).inv_mem h),?_⟩,
    fun l hl=>(hg l hl).1,?_⟩
  · intro l hl hprime
    obtain ⟨v,a,hv,hg'⟩:=(hg l hl).2
    refine ⟨v,c*a,hv,?_,?_⟩
    · change c*(g l).val*c⁻¹=_
      rw [hg',opposite_vertex (a:=c*a) (b:=a) v, mul_inv_cancel_right]
    · rw [inv_mul_cancel_left,hg']
  · unfold AgainstAll at ha
    filter_upwards [ha] with i hi u n l
    obtain ⟨⟨v,hv⟩,hi'⟩:=hi
    exact turn_clocks (f:=f l) (g:=g l) hθ hv hi' hc rfl u n

def CorrectAt (m:ℚ) (S:Finset ℕ) (b:ℕ→ℤ) : Prop :=
  ∀q∈S,∀[Fact q.Prime],q∣ReciprocalSums.DescentCohomology.Geometry.bad m ∧ b q=badTrace m q

theorem admissible_move {l k:ℕ} (hNd:N=d^2) (hl:l∈tame d) (hk:k.Prime)
    (hkN:N<k) (w:ℕ) : ¬l∣2^w*k:=by
  obtain ⟨hne,hmem⟩:=Finset.mem_erase.mp hl
  obtain ⟨hp,hdiv,_⟩:=Nat.mem_primeFactors.mp hmem
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  · have hlk: l=k:=(Nat.prime_dvd_prime_iff_eq hp hk).mp h
    have hdN : d∣N := by rw [hNd];exact dvd_pow_self d (by decide : 2≠0)
    exact not_le.mpr hkN (hlk ▸ Nat.le_of_dvd (NeZero.pos N) (hdiv.trans hdN))

theorem associated_table {A B : Type} [CommMonoid B] (f g:A→B)
    (h:∀i,Associated (f i) (g i)) (l:Finset A) :
    Associated (∏i∈l,f i) (∏i∈l,g i):=by
  classical
  induction l using Finset.induction_on with
  | empty=>rw [Finset.prod_empty,Finset.prod_empty]
  | @insert x l hx ih=>
    rw [Finset.prod_insert hx,Finset.prod_insert hx]
    exact (h x).mul_mul ih

theorem ledger_assoc [∀l:S,Fact l.val.Prime] (hc:CorrectAt m S euler)
    (h₂:(2:O)∈maximalIdeal O) (n:ℕ) (f:ℕ→cutGroup χ) :
    Associated (tameLedger m S θ η U₀ h₂ n f)
      (ReciprocalSums.DescentCohomology.Ink.live h₂ n (cascade S.toList (straight euler) (toothLimit ∘ oldTooth θ η U₀ n ∘ f))) := by
  rw [tameLedger,cascade,Finset.prod_map_toList,map_prod]
  conv_rhs => rw [← Finset.prod_coe_sort]
  apply associated_table
  intro l
  obtain ⟨hd,hb⟩:=hc l.val l.property
  rw [localEuler,if_pos hd,badEuler]
  by_cases hz:badTrace m l.val=0
  · rw [if_pos hz,map_one]
    apply Associated.symm
    rw [associated_one_iff_isUnit]
    have he:IsUnit (ReciprocalSums.DescentCohomology.Ink.live h₂ n 2):=by
      rw [ReciprocalSums.DescentCohomology.Ink.live,RingHom.comp_apply,map_ofNat]
      exact IsLocalization.Away.algebraMap_isUnit _
    have hr:=den_unit (ReciprocalSums.DescentCohomology.Ink.live h₂ n) he (d:=(l.val:O)) (Nat.cast_ne_zero.mpr
      (show l.val.Prime from Fact.out).ne_zero)
    simpa only [Function.comp_apply,Numerator.eval,straight,hb,hz,Int.cast_natCast,
      Int.cast_zero,zero_mul,sub_zero,add_zero,map_natCast] using hr
  rw [if_neg hz]
  simp only [Function.comp_apply,Numerator.eval,straight,hb,Int.cast_natCast,
    Int.cast_zero,zero_mul,add_zero]
  exact Associated.refl _

theorem Sail.charge_at
    {P:I (n+1)→Tape}
    (hP:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀' P)
    (hD:Dialed χ b₀ θ u c₀') (hZ:NormalLog (m:=m) Z)
    (hr:Tendsto r₀ U₀ atTop) (hw:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hNd:N=d^2) (hb:Allow d euler) (h2:2∣d)
    (hp:Param M m hd (trim euler [2]) V c₁) (hc:OpenAt M d p)
    (hm':Param M' m hN (trim euler [2]) V c₁) (hc':ClearAt M' N p)
    (hu':Param J m hN 0 V (scaledOdd d c₁)) (hu'':ClearAt J N p)
    (f g:ℕ→cutGroup χ)
    (hv:∀q∈tame d,∀k:ℕ,0<k→¬q∣k→Hits ιc X.o k (g q) (twig X.πN q))
    (hf:∀ᶠ i in U₀,∀u:Oˣ,∀n:ℕ,∀q,trimAt u θ (η i) n (f q)= -trimAt u θ (η i) n (g q))
    (hcost:CorrectAt m (tame d) euler) :
    Continuous θ → (∀ᶠ i in U₀,Odd (r₀ i)) →
    ∃(Y':∀i,I (height (r₀ i))→Geom (m:k₂)) (P':I (n+1)→Tape),
      Sail sm hs b₀ X M' ιc π₀ z D u θ r₀ E₀ η Y' U₀ Z n c₀' P' ∧
      Charged m (tame d) θ η U₀ f g n P P':=by
  intro hC hodd
  obtain ⟨Y',P',hP',hread⟩:=hP.fresh (l:=(tame d).toList) (δ:=straight euler) (v₀:=f) (g:=g)
    hC hD hZ hodd hw M' (hf.mono fun _ hi=>hi u n) (by
    filter_upwards [hr.eventually (eventually_gt_atTop N)] with i hi P R hrep j
    have hk:=(Fact.out : (r₀ i).Prime)
    have hcop:(r₀ i).Coprime N:=
      hk.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) hi)
    refine deep_tracks X.S ho hχ sm.gates.1.ne' sm.gates.2.1.ne hNd hb h2 hp hc hm' hc' hu' hu''
      ιc (D (n+1)) R P hcop g ?_ j
    intro q hq
    exact hv q hq _ (mul_pos (by positivity) hk.pos) (admissible_move hNd hq hk hi _))
  refine ⟨Y',P',hP',?_⟩
  intro hprime h₂
  have hpos:=hread h₂
  have hneg:=common_reverse h₂ (tame d).toList (straight euler)
    (oldTooth θ η U₀ n ∘ g) (oldTooth θ η U₀ n ∘ f) (by
      intro q hq
      have he:oldTooth θ η U₀ n (f q)= -oldTooth θ η U₀ n (g q):=
        opposite_tooth hw (hf.mono fun _ hi=>hi 1 n q)
      exact neg_eq_iff_eq_neg.mp he.symm) hpos
  have hu:IsUnit (2:Fiber O n):=by
    have h₂':IsUnit (ReciprocalSums.DescentCohomology.Ink.live h₂ n 2):=by
      rw [ReciprocalSums.DescentCohomology.Ink.live,RingHom.comp_apply,map_ofNat]
      exact IsLocalization.Away.algebraMap_isUnit _
    rwa [map_ofNat] at h₂'
  constructor
  · rw [hpos]
    exact ((ledger_assoc (θ:=θ) (η:=η) (U₀:=U₀) hcost h₂ n f).trans
      (associated_mul_unit_right _ _ hu)).mul_right _
  · rw [hneg]
    exact ((ledger_assoc (θ:=θ) (η:=η) (U₀:=U₀) hcost h₂ n g).trans
      (associated_mul_unit_right _ _ hu)).mul_right _

theorem aligned_hits (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hNd:N=d^2) (hθ:Visible (cutGroup χ) (tame d) θ)
    (ιc:AA→+*ℂ) (X:WithEis W p N q) (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1) : AlignedHits X ιc χ d:=by
  obtain ⟨b,hb⟩:=X.marked hu
  intro l hl hpl v hv
  have hn:l∈tame N:=by
    rw [hNd,tame,Nat.primeFactors_pow d (by decide : 2≠0)]
    exact hl
  obtain ⟨hdiv,P,he,_⟩:=hb l hn
  have hlarge:2<l:=by
    have hle:=hpl.out.two_le
    have hne:=(Finset.mem_erase.mp hl).1
    omega
  rw [show twig X.πN l=RingHom.ker P.l by rw [twig,dite_eq_left hdiv,he]]
  exact Ferry.fixed_prime X.o P X.S ho hχ ιc X.even hlarge (hθ.2.2.2.2.2 l hl).1 v hv

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
