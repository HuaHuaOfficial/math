import ReciprocalSums.Cohomology.CrossMHull
import ReciprocalSums.GaloisActions.CrossGStage

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace ReciprocalSums.CrossPrime.Triad.Starboard
set_option maxHeartbeats 2300000
open ReciprocalSums.Selmer (Quad Γ Ω Cuts ι)
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.CrossPrime.Triad.Geometry ReciprocalSums.CrossPrime.Triad.Stage ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Glue
open ReciprocalSums.DescentCohomology.Geometry (directions)
open ReciprocalSums.DescentCohomology.Starboard (outside_away)
open ReciprocalSums.DescentCohomology.Stage (product prod_good)
open ReciprocalSums.DescentCohomology.First (Separated OddPlaces)
open ReciprocalSums.DescentCohomology.Horizontal (Four hull scalar_inside)
open ReciprocalSums.CrossPrime.Triad.Horizontal (launch launch_inj launch_two launch_u)
open PowerSeries Filter NumberField ReciprocalSums.TameSymbols
open scoped Classical Topology

section
variable {K : Type} [Field K]
def shifts (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) : ReciprocalSums.DescentCohomology.Wing.Datum (Cell m D s v I F a b n) where
  a := a
  b := b
  n := n
  T := T
  U := U
  killed := killed
  tzero := t_zero
  uzero := u_zero
  swap := LinearMap.ext commute
end
variable {K L:IntermediateField ℚ AA} {i:AA ≃ₐ[K] Ω K}
    {m₀ m₁:ℚ} {ρ:Γ K→*K.fixingSubgroup} {S:Finset ℕ} {F:K→+*ℚ_[2]}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {r q d k a b n:ℕ} {z:K.fixingSubgroup} {ψ:K.fixingSubgroup→*Digit (height r)}
    {B:Mat d} {R:Set (Mat d)}
theorem upright [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    [K.fixingSubgroup.Normal] [NumberField L] {δ ω:𝓞 K}
    (sm:RadicalFrame m₀ m₁) (he:Intertwines i ρ) (hc:Continuous ρ)
    (hθ:Visible K.fixingSubgroup S θ) (hK:K.fixingSubgroup.index=2)
    (hop:IsOpen (K.fixingSubgroup : Set GI)) (hz:Separated ρ F)
    (hl:ReciprocalSums.DescentCohomology.First.Cut ρ (ReciprocalSums.DescentCohomology.Tame.bit ρ θ) L)
    (hd:q.Prime) (hm:q%16=7)
    (hδ:δ^2= -(q:𝓞 K)) (hw:2*ω=1+δ)
    (hb:K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ))
    (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hr:r.Prime) (ho:¬r∣2) (hq:¬r∣q) (hf:¬r∣product S)
    (y:K.fixingSubgroup) (hfr:AbsoluteFrob r y.val) (hv:shave 2 (θ y)=1)
    (hψ:Signed r z ψ) (h₀:ReciprocalSums.DescentCohomology.Repair.ScalarAt ρ S r F)
    (ha:7≤cutSize r) (hA:AtMatrix K m₀ m₁ r S ρ θ ψ F d B R) :
    (X:PS)^(2*Nat.card (OddPlaces L (product S))+16) ∣ ReciprocalSums.DescentCohomology.Glue.under (ReciprocalSums.DescentCohomology.Glue.edge B.det):=by
  obtain ⟨ht,_,e,l,g,t,_,hr',hB,_⟩:=hA
  let ξ:=qθ ρ θ r
  let v:=Artin.project (ψ.comp ρ)
  let I:=outside ρ r S
  let a:=cutSize r
  let n:=16*a
  let W:=shifts (m₀:K) (m₁:K) (Artin.project ξ) v I F a a n
  have hseen:ReciprocalSums.DescentCohomology.Wing.Sees W l:=by
    intro x _ ht' _ hx
    apply (injective_iff_map_eq_zero _).mp hr'.1
    funext j
    change l j.1 ((T^j.2.val) x)=0
    change T x=0 at ht'
    rcases Nat.eq_zero_or_pos j.2.val with h|h
    · rw [h,pow_zero];exact hx _
    obtain ⟨u,hu⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hu,pow_succ,mul_apply_eq_comp,ht',map_zero,map_zero]
  have hi:∀j u,ReciprocalSums.DescentCohomology.Wing.row W l (B j) u=0:=by
    rw [hB]
    exact fun j u=>sheet_relation l hr' j u
  have hx:Continuous ξ:=(shave_cont _).comp (hθ.1.comp hc)
  have ho':∀w∈I,ξ w=1:=by
    intro w hw
    change shave _ (θ (ρ w))=1
    rw [(directions hw hθ hψ).1,map_one]
  have h₈:1+8≤height r:=by omega
  have hm':(m₀:K)≠0:=Rat.cast_ne_zero.mpr (sm.pos.trans sm.lt).ne'
  have hl':(m₀:K)≠(m₁:K):=by exact_mod_cast sm.lt.ne'
  have hd':(m₁:K)≠0:=Rat.cast_ne_zero.mpr sm.pos.ne'
  have hκ:∀w:Γ K,bits (1:Quad K) w=0:=by
    intro w; simp [bits]
  have hf':∀w∈I,bits (1:Quad K) w=0:=fun g _=>hκ g
  obtain ⟨f⟩:=scalar_inside h₈ hx ho' (outside_away hS) h₀ hf'
  let Z:=ReciprocalSums.DescentCohomology.Horizontal.Four ξ ρ (product S*r) F
  have ha':0<a:=by dsimp only [a];omega
  let φ:=fun x:Z×Z=>launch hm' hl' hd' h₈ hκ (f x) v n ha' ha
  have hi':Function.Injective φ:=(launch_inj hm' hl' hd' h₈ hκ v n ha' ha).comp f.injective
  have h₂:∀x,(2:ℕ) • φ x=0:=fun x=>launch_two hm' hl' hd' h₈ hκ (f x) v n ha' ha
  have hU:∀x,W.U (φ x)=0:=fun x=>launch_u hm' hl' hd' h₈ hκ (f x) v n ha' ha
  let _:Finite (Z×Z):=ReciprocalSums.DescentCohomology.Volume.finite W l hseen φ hi' h₂ hU
  let _:Finite Z:=Finite.of_injective (fun x:Z=>(x,x)) (fun _ _ hh=>congrArg Prod.fst hh)
  let _:Finite (ReciprocalSums.DescentCohomology.Tame.Scalar 3 (series (ReciprocalSums.DescentCohomology.Tame.dir ρ θ (height r))) ρ (product S*r) F):=‹Finite Z›
  have hc':2^(Nat.card (OddPlaces L (product S))+8)≤Nat.card Z:=
    ReciprocalSums.DescentCohomology.Quartet.actual_size he hc hθ hK hop hz (by omega:2≤height r) hl hd hm hδ hw hb
      (prod_good hS).1 hr ho hq hf y hfr hv
  refine ReciprocalSums.DescentCohomology.Volume.bound W l hseen φ hi' h₂ hU ?_ B hi
  rw [Nat.card_prod,show 2*Nat.card (OddPlaces L (product S))+16=
    (Nat.card (OddPlaces L (product S))+8)+(Nat.card (OddPlaces L (product S))+8) by omega,
    pow_add]
  exact Nat.mul_le_mul hc' hc'
end ReciprocalSums.CrossPrime.Triad.Starboard
