import ReciprocalSums.LocalOperators.SpareAll
import ReciprocalSums.LocalOperators.OddBound
import ReciprocalSums.LocalOperators.Height
import ReciprocalSums.LocalOperators.Outer
import ReciprocalSums.LocalOperators.CarryAll
import ReciprocalSums.Descent.QuadraticForms.Labels
import ReciprocalSums.Descent.QuadraticForms.Global

/-! Cardinal comparison of actual strict scalar cochains,
using all odd restrictions at most once. No characteristic length bound
is postulated. The global detection assertion remains an explicit input. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.TameSymbols Filter ReciprocalSums.DescentCohomology.Support ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Block
open ReciprocalSums.ResidualRepresentations ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open scoped Pointwise Classical Topology

variable {K : IntermediateField ℚ AA}
  {ρ : Γ K →* K.fixingSubgroup} {r:ℕ} {F : K →+* ℚ_[2]} {S : Finset ℕ}

structure OddSlot (K:IntermediateField ℚ AA) where
  p:ℕ
  prime: Fact p.Prime
  odd:p≠2
  U:Subgroup (Γ (@Padic p prime))
  wide:IsOpen (U:Set (Γ (@Padic p prime)))
  e:U→*Γ K
  near:Continuous e

def reports (s:OddSlot K) (c:Γ K→Γ K→ZMod 2) : Prop :=
  SplitOn ⊤ (along s.e c)

def Seen {I:Type} (ρ:Γ K→*K.fixingSubgroup) (r:ℕ) (S:Finset ℕ) (F:K→+*ℚ_[2])
    (t:I→OddSlot K) : Prop :=
  ∀c:Γ K→Γ K→ZMod 2,Two (placed (ReciprocalSums.ResidualRepresentations.outside ρ r S) F) (binary K) c →
    (∀i,reports (t i) c) → SplitOn ⊤ c

theorem form_of {c:Γ K→Γ K→ZMod 2} (h:Two (placed (ReciprocalSums.ResidualRepresentations.outside ρ r S) F) (binary K) c) :
    Form c := by
  refine ⟨h.near,?_,fun g hg=>h.inert g (Or.inr hg),h.eqn⟩
  intro x hx y _
  rw [Subgroup.mem_bot.mp hx]
  exact (h.inert 1 (Or.inr odd_unit) y).1

theorem reports_sub (s:OddSlot K) {c d:Γ K→Γ K→ZMod 2}
    (hc:Form c) (hd:Form d) (h:reports s c ↔ reports s d) : reports s (c-d):=by
  let _ : Fact s.p.Prime:=s.prime
  exact odd_bit s.p s.odd s.U s.wide s.near hc hd h

theorem seen_bound {q:ℕ} {χ:Quad ℚ} (hp:q.Prime) (hm:q%16=7) (hp7:7<q)
    (hχ:Cuts (-(q:ℚ)) χ)
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hr:r≠0) (F:cutField χ→+*ℚ_[2])
    (h:letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ
       ∃t:OddPlaces (cutField χ) (r*∏p∈S,p)→OddSlot (cutField χ), Seen ρ r S F t) :
    (letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ; ScalarAt ρ S r F) := by
  let := ReciprocalSums.QuadraticOrders.cut_number_field hχ
  let K:=cutField χ
  let I:=OddPlaces K (r*∏p∈S,p)
  let D:=placed (ReciprocalSums.ResidualRepresentations.outside ρ r S) F
  let A:=binary K
  obtain ⟨t,ht⟩:=h
  have : Finite I:=Set.Finite.to_subtype (prime_finite K r hr hS)
  let _ : Fintype I:=Fintype.ofFinite I
  let test:Block.Classes D A→I→Bool:=fun a w=>decide (reports (t w) (Block.repr a).val)
  have hi:Function.Injective test:=by
    intro a b hab
    have e : ∀w,reports (t w) ((Block.repr a).val-(Block.repr b).val) := by
      intro w
      apply reports_sub _ (form_of (Block.repr a).property) (form_of (Block.repr b).property)
      simpa only [test,decide_eq_decide] using congrFun hab w
    have hz:=(Block.repr a).property.sub (Block.repr b).property
    have hv:=scrub_cut hp hm hp7 hχ he hc hS hr F hz (ht _ hz e)
    exact (label_repr a).symm.trans ((label_eq.mpr hv).trans (label_repr b))
  obtain ⟨v⟩:=same_base ρ r S F
  have hc':Nat.card (Block.First D A)=2^Nat.card I:=
    (Nat.card_congr v).symm.trans (cut_scalar hp hm hp7 hχ he hc hS hr F).1
  have hf:Finite (Block.First D A):=Nat.finite_of_card_ne_zero
    (hc'.trans_ne (pow_ne_zero _ (by decide)))
  let _ : Fintype (Block.First D A):=Fintype.ofFinite _
  have hh:Fintype.card (I→Bool)=Fintype.card (Block.First D A):=by
    rw [Fintype.card_fun,Fintype.card_bool,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,hc']
  exact ⟨hf,⟨(⟨test,hi⟩ : Block.Classes D A ↪ (I→Bool)).trans (Fintype.equivOfCardEq hh).toEmbedding⟩⟩

end ReciprocalSums.DescentCohomology.Repair
end

/-! The last global input for the scalar bound is
precisely the one-missing-dyadic-place Hasse assertion on the true
quadratic cut. The finite list of odd tests is not an input. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Carrier
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField cut_fixing cut_open)
open scoped Classical Topology

variable {χ:Quad ℚ} {r:ℕ} {S:Finset ℕ} {F:cutField χ→+*ℚ_[2]}
  {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
  {b:cutGroup χ≃*Γ (cutField χ)} {c:Γ (cutField χ)→Γ (cutField χ)→Scalar}

def cutHasse (χ:Quad ℚ):Prop:=
  ∀a:G,∀z:Function2,Kept (cutGroup χ) z→
    Away (missing (cutGroup χ) a) (cutGroup χ) z→SplitOn (cutGroup χ) z

def probe (hb:Continuous b) (p:ℕ) [h:Fact p.Prime] (ho:p≠2) (a:G) : OddSlot (cutField χ) where
  p:=p
  prime:=h
  odd:=ho
  U:=(cutGroup χ).comap (atVertex p a).toMonoidHom
  wide:=(ReciprocalSums.EllipticCurves.Center.cut_open χ).preimage (atVertex p a).continuous
  e:=localMap b (atVertex p a)
  near:=local_near b hb (atVertex p a)

theorem probe_char (hb:Continuous b) (p:ℕ) [h:Fact p.Prime] (ho:p≠2) (a:G)
    (hc:reports (probe hb p ho a) c):
    exactAt (cutGroup χ) (copy b c) (twistedRes (site p) a):=
  carry_local (ReciprocalSums.EllipticCurves.Center.cut_open χ) b (atVertex p a) hc

theorem outside_char (hb:Continuous b) (hρ:Function.Surjective ρ)
    (he:∀t:cutGroup χ,(ρ (b t)).val=t.val)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (p:ℕ) [Fact p.Prime] (ho:p≠2)
    (hn:¬p∣r*∏q∈S,q) (a:G)
    (hc:Two (placed (ReciprocalSums.ResidualRepresentations.outside ρ r S) F) (binary (cutField χ)) c):
    exactAt (cutGroup χ) (copy b c) (twistedRes (site p) a):=by
  let u:=probe hb p ho a
  apply probe_char hb p ho a
  exact off_restriction p ho u.U u.wide hρ hS hn a u.e u.near
    (fun x=>he ⟨atVertex p a x.val,x.property⟩) hc

def selected (hρ:Continuous ρ) (F:cutField χ→+*ℚ_[2]):Γ ℚ_[2]→ₜ*G where
  toFun x:=(ρ (resGal F x)).val
  map_one':=by rw [map_one,map_one];rfl
  map_mul' x y:=by rw [map_mul,map_mul];rfl
  continuous_toFun:=continuous_subtype_val.comp (hρ.comp (resGal F).continuous)

theorem local_zero (hρ:Continuous ρ) (hinj:Function.Injective ρ)
    (he:∀t:cutGroup χ,(ρ (b t)).val=t.val)
    (hc:Two (placed (ReciprocalSums.ResidualRepresentations.outside ρ r S) F) (binary (cutField χ)) c):
    exactAt (cutGroup χ) (copy b c) (selected hρ F):=by
  let v:=selected hρ F
  have hv (x:Γ ℚ_[2]):v x∈cutGroup χ:=by
    rw [←cut_fixing]
    exact (ρ (resGal F x)).property
  have hr (x:Γ ℚ_[2]):b (pin (cutGroup χ) (v x))=resGal F x:=by
    rw [pin_of _ _ (hv x)]
    apply hinj
    apply Subtype.ext
    exact he ⟨_,hv x⟩
  refine ⟨fun _=>0,fun _=>Filter.Eventually.of_forall (fun _=>rfl),?_⟩
  intro x _ y _
  change c (b (pin (cutGroup χ) (v x))) (b (pin (cutGroup χ) (v y)))=_
  rw [hr,hr,add_zero,sub_zero]
  exact hc.strict _ ⟨x,rfl⟩ _ ⟨y,rfl⟩

theorem census (hb:Continuous b) [NumberField (cutField χ)] (N:ℕ) :
    ∃t:OddPlaces (cutField χ) N→OddSlot (cutField χ),
      ∀z:Γ (cutField χ)→Γ (cutField χ)→Scalar,Kept (cutGroup χ) (copy b z)→
        (∀i,reports (t i) z)→
        ∀p:ℕ,∀ [hp:Fact p.Prime],p≠2→p∣N→∀a:G,
          exactAt (cutGroup χ) (copy b z) (twistedRes (site p) a):=by
  obtain ⟨label,hl,hs⟩:=odd_labels (ReciprocalSums.EllipticCurves.Center.cut_open χ) N
  have hi (i:OddPlaces (cutField χ) N):
      ∃w:OddSlot (cutField χ),∀z:Γ (cutField χ)→Γ (cutField χ)→Scalar,
        reports w z→exactAt (cutGroup χ) (copy b z) (twistedRes (label i).1 (label i).2):=by
    obtain ⟨p,hp,eq,ho,_⟩:=hl i
    rw [eq]
    exact ⟨probe hb p ho (label i).2,fun z hz=>probe_char hb p ho _ hz⟩
  choose t ht using hi
  refine ⟨t,?_⟩
  intro z hz h p hp ho hn a
  obtain ⟨i,eq,x,hx,s,rfl⟩:=hs p ho hn a
  have hv:=ht i z (h i)
  rw [eq] at hv
  exact hz.double (site p) (label i).2 hv hx s

theorem scalar_from_cut {q:ℕ} (hp:q.Prime) (hm:q%16=7) (hp7:7<q)
    (hχ:Cuts (-(q:ℚ)) χ)
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Continuous ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hr:r≠0) (F:cutField χ→+*ℚ_[2])
    (hh:cutHasse χ) :
    (letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ; ScalarAt ρ S r F) := by
  let := ReciprocalSums.QuadraticOrders.cut_number_field hχ
  apply seen_bound hp hm hp7 hχ he hρ hS hr F
  obtain ⟨b,hb,hs,hf⟩:=change_cut he hρ
  obtain ⟨t,ht⟩:=census hb (r*∏q∈S,q)
  obtain ⟨τ,hτ⟩:=TateImage.real_exists
  have hτ':χ τ≠1:=by rw [hτ.outside hp.pos hχ];decide
  obtain ⟨A,hA⟩:=dyadic_label he F hτ'
  refine ⟨t,?_⟩
  intro z hz hl
  have hk:=lift_cut (ReciprocalSums.EllipticCurves.Center.cut_open χ) b hb (form_of hz)
  apply recover_cut b hs
  apply hh A _ hk
  intro v a ha
  cases v with
  | none =>
    have hn:copy b z 1 1=0:=by
      obtain ⟨U,_,_,_,h⟩:=hk.power
      exact h _ U.one_mem _ U.one_mem
    exact real_split (show -(q:ℚ)<0 from neg_neg_of_pos (by exact_mod_cast hp.pos)) hχ a hn
  | some u =>
    let p:=u.val
    letI : Fact p.Prime:=⟨u.property⟩
    by_cases h:p=2
    · have hv:some u=dyad:=congrArg some (Subtype.ext h)
      rw [hv] at ha ⊢
      obtain ⟨g,hg,eq⟩:=hA a ha
      exact hk.translate hg (local_zero hρ he.bijective.1 hf hz) eq
    by_cases hd:p∣r*∏q∈S,q
    · exact ht z hk hl p h hd a
    exact outside_char hb he.bijective.2 hf hS p h hd a hz

end ReciprocalSums.DescentCohomology.Carrier
end

/-! One and the same prescribed row of split primes and
characters. No reselection of the finite quotient, local side, or filter.
The full limiting submodule (not just its determinant) is principal
by left multiplication in the matrix ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit
open PowerSeries Matrix ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter NumberField Ideal IsLocalRing
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.QuadraticOrders ReciprocalSums.DescentCohomology.Stage
open PowerSeries.WithPiTopology
open scoped Classical Topology PowerSeries.WithPiTopology
open ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Block

variable {K:IntermediateField ℚ AA} [NumberField K] {k d r M:ℕ} {m ε:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup} {e₀:AA ≃ₐ[K] Ω K}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}
    {B W:Mat d} {R:Set (Mat d)}

theorem stage_left (h:AtMatrix K m r S ρ θ ψ F d B R)
    (hw:W∈R) (Q:Mat d) : Q*W∈R := by
  obtain ⟨_,_,_,l,_,_,_,_,_,_,_,hr,_⟩:=h
  rw [hr] at hw ⊢
  exact fun i=>IntegralRow.combine W hw (Q i)

variable {ι₀:Type} {V:Ultrafilter ι₀} {p:ι₀→ℕ}

def FullRows (V:Ultrafilter ι₀) (R:ι₀→Set (Mat d)) : Set (Mat d) :=
  {W | ∃Z:ι₀→Mat d, (∀ᶠ i in V,Z i∈R i) ∧ Tendsto Z V (𝓝 W)}

theorem full_rows (s:Sample k ε m) (he:Intertwines e₀ ρ) (hc:Continuous ρ)
    (hB:divisors (bad m) ⊆ S) (hθ:Visible K.fixingSubgroup S θ)
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    {B₀:ι₀→Mat d} {T:ι₀→Set (Mat d)}
    (hr:∀ᶠ i in V,OnRows m ρ S θ (p i) F (B₀ i) (T i))
    (h0:∀ᶠ i in V,ScalarAt ρ S (p i) F) (hL:Tendsto B₀ V (𝓝 B))
    (hr':∀ᶠi in V,B₀ i∈T i) :
    Ideal.span (FullMinors V T)=Ideal.span {B.det} ∧
    FullRows V T=Set.range (fun Q:Mat d=>Q*B) := by
  obtain ⟨h,h'⟩:=integral_fitting s he hc hB hθ hp hr h0 hL hr'
  refine ⟨h,Set.ext fun W=>⟨?_,?_⟩⟩
  · rintro ⟨Z,hZ,hW⟩
    obtain ⟨Q,heq⟩:=h' Z W hW hZ
    exact ⟨Q,heq.symm⟩
  · rintro ⟨Q,rfl⟩
    refine ⟨fun i=>Q*B₀ i,?_,tendsto_const_nhds.mul hL⟩
    filter_upwards [hr,hr'] with i hi hi'
    obtain ⟨_,_,_,_,hA⟩:=hi
    exact stage_left hA hi' Q

def Realized (m:ℚ) (ρ:Γ K→*K.fixingSubgroup) (S:Finset ℕ)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:K→+*ℚ_[2])
    (p:ι₀→ℕ) (φ:∀i:ι₀,K.fixingSubgroup→*Digit (height (p i))) (M:ℕ)
    (V:Ultrafilter ι₀) : Prop :=
  ∃ d ≤ M, ∃ (A:ι₀→Mat d) (L:Mat d) (R:ι₀→Set (Mat d)),
    (∀ᶠ i in V,AtMatrix K m (p i) S ρ θ (φ i) F d (A i) (R i) ∧ Valid (R i) (A i) ∧
      Size m S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(d*(cutSize (p i)+1))) ∧
    Tendsto A V (𝓝 L) ∧ (∀a b n,∀ᶠ i in V,Fold a b n (A i) L) ∧
    Tendsto (fun i=>(A i).det) V (𝓝 L.det) ∧ Nine.residual L.det=X^d ∧
    PowerSeries.map (residue ℤ_[2]) (constantCoeff L.det)≠0 ∧
    Ideal.span (Limit.limits V R)=Ideal.span {(X:PS)^d} ∧
    Ideal.span (FullMinors V R)=Ideal.span {L.det} ∧
    FullRows V R=Set.range (fun Q:Mat d=>Q*L)

theorem realize_fixed (s:Sample k ε m) (he:Intertwines e₀ ρ) (hc:Continuous ρ)
    (hB:divisors (bad m) ⊆ S) (hθ:Visible K.fixingSubgroup S θ)
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (φ:∀i:ι₀,K.fixingSubgroup→*Digit (height (p i)))
    (hr:∀ᶠ i in V,(∃z:K.fixingSubgroup,Signed (p i) z (φ i)) ∧
      StrictControl m ρ (p i) S ((φ i).comp ρ) ∧
      Towers K M m (p i) S ρ θ (φ i))
    (h0:∀ᶠ i in V,ScalarAt ρ S (p i) F) :
    Realized m ρ S θ F p φ M V := by
  let P (j:ℕ) (i:ι₀) (B:Mat j) (T:Set (Mat j)) :=
    AtMatrix K m (p i) S ρ θ (φ i) F j B T ∧ Valid T B ∧
      Size m S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(j*(cutSize (p i)+1))
  have hm : ∀ᶠ i in V,∃j≤M,∃(B:Mat j) (T:Set (Mat j)),
      P j i B T ∧ Valid T B ∧ Nine.residual B.det=X^j:=by
    filter_upwards [hp.eventually (eventually_gt_atTop 0),hr,h0] with i hi hfi hs
    obtain ⟨⟨z,hz⟩,ht,hf⟩:=hfi
    obtain ⟨j,hj,D,R,hD,hR,hd⟩:=hf.matrix hi F
    exact ⟨j,hj,D,R,⟨hD,hR,size_at s he hc hB hθ hz ht hi hD hs⟩,hR,hd⟩
  obtain ⟨j,hj,D,L,R,hP,hL,hfold,hd,hres,hc',hlim⟩:=Limit.realize_all V P hm
  refine ⟨j,hj,D,L,R,hP,hL,hfold,hd,hres,hc',hlim,?_⟩
  refine full_rows s he hc hB hθ hp ?_ h0 hL ?_
  · filter_upwards [hr,hP] with i hi hi'
    exact ⟨hi.1.choose,φ i,hi.1.choose_spec,hi.2.1,hi'.1⟩
  · exact hP.mono fun i hi=>hi.2.1.1

end ReciprocalSums.DescentCohomology.Repair
end

/-! No scalar Euler, relative Hasse or cardinal loss hypothesis.
The limit is formed on the prescribed moving row and ultrafilter. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.DescentCohomology.Stage ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Carrier
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup)
open scoped Classical Topology

variable {χ:Quad ℚ} {q r k M:ℕ} {m ε:ℚ} {S:Finset ℕ}
  {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
  {e₀:AA ≃ₐ[cutField χ] Ω (cutField χ)}

theorem actual_scalar (hp:q.Prime) (hm:q%16=7) (hp7:7<q)
    (hχ:Cuts (-(q:ℚ)) χ) (he:ReciprocalSums.RayClassGroups.Intertwines e₀ ρ) (hc:Continuous ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hr:r≠0) (F:cutField χ→+*ℚ_[2]) :
    (letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ; ScalarAt ρ S r F) := by
  exact scalar_from_cut hp hm hp7 hχ he hc hS hr F fun a z h hv=>
    binary_hasse (neg_neg_of_pos (by exact_mod_cast hp.pos)) hχ a z h.near h.eqn h.power hv

theorem true_limit {ι:Type} {V:Ultrafilter ι} {p:ι→ℕ}
    (hq:q.Prime) (hm:q%16=7) (hq7:7<q) (hχ:Cuts (-(q:ℚ)) χ)
    (s:Sample k ε m) (he:ReciprocalSums.RayClassGroups.Intertwines e₀ ρ) (hc:Continuous ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hB:divisors (bad m) ⊆ S)
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    (hθ:Visible (cutField χ).fixingSubgroup S θ)
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hn:∀ᶠ i in V,p i≠0)
    (φ:∀i:ι,(cutField χ).fixingSubgroup→*Digit (height (p i)))
    (F:cutField χ→+*ℚ_[2])
    (hr: letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ
         ∀ᶠ i in V,(∃z:(cutField χ).fixingSubgroup,Signed (p i) z (φ i)) ∧
           StrictControl m ρ (p i) S ((φ i).comp ρ) ∧
           Towers (cutField χ) M m (p i) S ρ θ (φ i)) :
    (letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ; Realized m ρ S θ F p φ M V) := by
  letI := ReciprocalSums.QuadraticOrders.cut_number_field hχ
  exact realize_fixed s he hc hB hθ hp φ hr
    (hn.mono fun _ hi=>actual_scalar hq hm hq7 hχ he hc hS hi F)

end ReciprocalSums.DescentCohomology.Repair
end
