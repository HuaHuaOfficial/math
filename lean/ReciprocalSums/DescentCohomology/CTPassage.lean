import ReciprocalSums.DescentCohomology.CTHull
import ReciprocalSums.DescentCohomology.CTBoth
import ReciprocalSums.LocalOperators.Height
import ReciprocalSums.DescentCohomology.CTKeeled
import ReciprocalSums.DescentCohomology.CTMatrixCut

/-!
# Install the T-window in the genuine geometric cochain module

There is no identification of the nonsplit two-torsion of J with
two trivial characters. The actual shear is retained before applying
the full geometric Galois action at every coefficient.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Horizontal
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.EllipticCurves.Tower Filter ReciprocalSums.SelmerCompanions ReciprocalSums.ResidualRepresentations
open ReciprocalSums.TameSymbols (bits)
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m D:K} {r:Ω K} {h a b n:ℕ}
    {ξ:Γ K→*Digit h} {χ:Quad K} {I:Set (Γ K)} {F:K→+*ℚ_[2]}

def takePair (i:ℕ) : Hull→+ZMod 2 × ZMod 2 where
  toFun x:=(x.1.val i,x.2.val i)
  map_zero':=rfl
  map_add' _ _:=rfl

theorem take_high (x:Hull) {i:ℕ} (hi:8 ≤ i) : takePair i x=0:=
  Prod.ext (x.1.property i hi) (x.2.property i (by omega))

theorem take_all (x y:Hull) (he:∀i,takePair i x=takePair i y) : x=y:=
  Prod.ext (Subtype.ext (funext fun i=>congrArg Prod.fst (he i)))
    (Subtype.ext (funext fun i=>congrArg Prod.snd (he i)))

def shear (w:ZMod 2) : (ZMod 2 × ZMod 2)→+ZMod 2 × ZMod 2 where
  toFun x:=(x.1+w*x.2,x.2)
  map_zero':=Prod.ext (show (0:ZMod 2)+w*0=0 by rw [mul_zero,zero_add]) rfl
  map_add' x y:=Prod.ext (by
    change x.1+y.1+w*(x.2+y.2)=x.1+w*x.2+(y.1+w*y.2)
    rw [mul_add,add_add_add_comm]) rfl

theorem take_glide (h₈:1+8≤h) (g:Γ K) (x:Hull) (i:ℕ) (hb:7≤b) :
    takePair i (hull ξ χ h₈ g x)=
      ∑j∈Finset.range (b+1),(Artin.project ξ g).choose j •
        shear (bits χ g) (takePair (i+j) x):=by
  have h₄:1+4≤h:=by omega
  let z:ZMod 2 × ZMod 2:=∑j∈Finset.range (b+1),(Artin.project ξ g).choose j • takePair (i+j) x
  have hz:z=((roll ξ h₈ g x.1).val i,(roll ξ h₄ g x.2).val i):=by
    apply Prod.ext
    · have hh:=map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2))
        (fun j=>(Artin.project ξ g).choose j • takePair (i+j) x) (Finset.range (b+1))
      simp only [map_nsmul] at hh
      exact hh.trans (roll_apply h₈ g x.1 i (b:=b) (by omega)).symm
    have hh:=map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 2))
        (fun j=>(Artin.project ξ g).choose j • takePair (i+j) x) (Finset.range (b+1))
    simp only [map_nsmul] at hh
    exact hh.trans (roll_apply h₄ g x.2 i (b:=b) (by omega)).symm
  change shear (bits χ g) ((roll ξ h₈ g x.1).val i,(roll ξ h₄ g x.2).val i)=_
  rw [←hz]
  unfold z
  simp only [map_sum,map_nsmul]

variable (hm:m≠0) (hl:m≠1) (hd:D≠0) (hr:r^2=ι K m)

def draw (i:ℕ) : Hull→+fiber m D :=
  (basis hm hl hd hr).symm.toAddMonoidHom.comp (takePair i)

theorem draw_read (i:ℕ) (x:Hull) :
    basis hm hl hd hr (draw hm hl hd hr i x)=takePair i x:=
  AddEquiv.apply_symm_apply _ _

theorem draw_deep (x:Hull) {i:ℕ} (hi:8 ≤ i) : draw hm hl hd hr i x=0:=by
  apply (basis hm hl hd hr).injective
  rw [draw_read,take_high x hi,map_zero]

theorem draw_move (hχ:Cuts m χ) (g:Γ K) (x:Hull) (i:ℕ) :
    basis hm hl hd hr (ReciprocalSums.ResidualRepresentations.move g (draw hm hl hd hr i x))=
      shear (bits χ g) (takePair i x):=by
  rw [←draw_read hm hl hd hr i x]
  exact frame_move hm hl hd hr hχ g _

theorem draw_roll (h₈:1+8≤h) (hχ:Cuts m χ) (g:Γ K) (x:Hull) (i:ℕ) (hb:7≤b) :
    draw hm hl hd hr i (hull ξ χ h₈ g x)=
      ∑j∈Finset.range (b+1),(Artin.project ξ g).choose j •
        ReciprocalSums.ResidualRepresentations.move g (draw hm hl hd hr (i+j) x):=by
  apply (basis hm hl hd hr).injective
  rw [draw_read,take_glide h₈ g x i hb,map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [map_nsmul,draw_move hm hl hd hr hχ]

def tile (x:Hull) : Board m D :=
  fun i j=>if j=0 then (draw hm hl hd hr i x).val else 0

theorem tile_zero : tile hm hl hd hr 0=0:=by
  funext i j
  simp [tile]

theorem tile_injective : Function.Injective (tile hm hl hd hr):=by
  intro x y e
  apply take_all
  intro i
  have eq:draw hm hl hd hr i x=draw hm hl hd hr i y:=by
    apply Subtype.ext
    simpa only [tile,ite_true] using congrFun (congrFun e i) 0
  rw [←draw_read hm hl hd hr,←draw_read hm hl hd hr i y,eq]

theorem tile_two (x:Hull) (i j:ℕ) : (2:ℕ) • tile hm hl hd hr x i j=0:=by
  unfold tile
  split
  · rw [two_smul]
    exact (draw hm hl hd hr i x).property
  exact smul_zero _

theorem tile_add (x y:Hull) :
    tile hm hl hd hr (x+y)=tile hm hl hd hr x+tile hm hl hd hr y:=by
  funext i j
  rw [Pi.add_apply,Pi.add_apply,tile,tile,tile]
  split
  · exact congrArg Subtype.val (map_add (draw hm hl hd hr i) x y)
  exact (zero_add _).symm

theorem tile_wave (h₈:1+8≤h) (hχ:Cuts m χ) (g:Γ K) (x:Hull)
    (v:Γ K→ℕ) (n:ℕ) (hb:7≤b) :
    tile hm hl hd hr (hull ξ χ h₈ g x)=
      wave (Artin.project ξ) v b n g (tile hm hl hd hr x):=by
  funext i j
  rw [wave_apply]
  have he (k:ℕ) :
      (∑l∈Finset.range (n+1),(v g).choose l •
        act m D g (tile hm hl hd hr x (i+k) (j+l)))=
        act m D g (tile hm hl hd hr x (i+k) j):=by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n)),
      Nat.choose_zero_right,one_smul,Nat.add_zero]
    intro l _ hl'
    rw [tile,ite_eq_right (show ¬j+l=0 by omega),act_zero,smul_zero]
  simp only [he]
  by_cases hj:j=0
  · subst j
    have he':=congrArg (fiber m D).subtype (draw_roll (ξ:=ξ) hm hl hd hr h₈ hχ g x i hb)
    rw [map_sum] at he'
    simp only [map_nsmul] at he'
    simp only [tile,ite_true]
    exact he'
  simp only [tile,ite_eq_right hj,act_zero,smul_zero,Finset.sum_const_zero]

variable (h₈:1+8≤h) (hχ:Cuts m χ)
    (x:Block.First (placed I F) (hull ξ χ h₈))

def launch (v:Γ K→ℕ) (n:ℕ) (ha:0<a) (hb:7≤b) :
    Cell m D (Artin.project ξ) v I F a b n :=
  ⟨fun g=>tile hm hl hd hr (x.val g),by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro g i j
      rw [show (2:ℕ)^a=2^(a-1)*2 by rw [←pow_succ,Nat.sub_add_cancel ha],
        mul_smul,tile_two,smul_zero]
    · intro g i j hij
      by_cases hj:j=0
      · simp [tile,draw_deep hm hl hd hr (x.val g) (show 8 ≤ i by omega)]
      simp only [tile,ite_eq_right hj]
    · intro i j g
      filter_upwards [x.property.1.near g] with f hf
      exact congrArg (fun w=>tile hm hl hd hr w i j) hf
    · intro g hg
      exact (congrArg (tile hm hl hd hr) (x.property.1.vanish (show g∈(placed I F).outside from Or.inl hg))).trans (tile_zero hm hl hd hr)
    · intro g
      exact (congrArg (tile hm hl hd hr) (x.property.1.strict (resGal F g) ⟨g,rfl⟩)).trans (tile_zero hm hl hd hr)
    intro g f
    have h₁:x.val g+hull ξ χ h₈ g (x.val f)-x.val (g*f)=0:=
      congrFun (congrFun x.property.2 g) f
    change tile hm hl hd hr (x.val (g*f)) = tile hm hl hd hr (x.val g) + wave (Artin.project ξ) v b n g (tile hm hl hd hr (x.val f))
    rw [←sub_eq_zero.mp h₁,tile_add,tile_wave hm hl hd hr h₈ hχ g (x.val f) v n hb]⟩

theorem launch_inj (v:Γ K→ℕ) (n:ℕ) (ha:0<a) (hb:7≤b) :
    Function.Injective (fun y:Block.First (placed I F) (hull ξ χ h₈)=>
      launch hm hl hd hr h₈ hχ y v n ha hb):=by
  intro y z e
  exact Subtype.ext (funext fun g=>tile_injective hm hl hd hr (congrFun (congrArg Subtype.val e) g))

theorem launch_two (v:Γ K→ℕ) (n:ℕ) (ha:0<a) (hb:7≤b) :
    (2:ℕ) • launch hm hl hd hr h₈ hχ x v n ha hb=0:=by
  apply Subtype.ext
  funext g i j
  exact tile_two hm hl hd hr _ _ _

theorem launch_u (v:Γ K→ℕ) (n:ℕ) (ha:0<a) (hb:7≤b) :
    U (launch hm hl hd hr h₈ hχ x v n ha hb)=0:=by
  apply Subtype.ext
  funext g i j
  rw [u_apply]
  change tile hm hl hd hr (x.val g) i (j+1)=0
  rw [tile,ite_eq_right (Nat.succ_ne_zero _)]

end ReciprocalSums.DescentCohomology.Horizontal
end

/-!
# The horizontal lower bound for actual J matrix presentations
At the same r as the signed probe. Every integral matrix of relations
for the same geometric rows has true T order at least 2s+16 at U=0.
This is not an inference from the U-axis residual order.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Starboard
open ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Stage ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Glue
open ReciprocalSums.DescentCohomology.First (Separated OddPlaces)
open ReciprocalSums.DescentCohomology.Horizontal (Four hull launch launch_inj launch_two launch_u scalar_inside)
open PowerSeries Filter NumberField ReciprocalSums.TameSymbols
open scoped Classical Topology

variable {K L:IntermediateField ℚ AA} {i:AA ≃ₐ[K] Ω K}
    {m ε:ℚ} {ρ:Γ K→*K.fixingSubgroup} {S:Finset ℕ} {F:K→+*ℚ_[2]}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {r q d k a b n:ℕ} {z:K.fixingSubgroup} {ψ:K.fixingSubgroup→*Digit (height r)}
    {B:Mat d} {R:Set (Mat d)}

theorem outside_away (hS:∀p∈S,p.Prime ∧ ¬p∣2) :
    outside ρ r S ⊆ ReciprocalSums.DescentCohomology.First.away ρ (product S*r):=by
  intro g hg
  have hx:=Wires.subset_plain hS hg
  change Off (2*(r:ZI)*(product S:ZI)) (ρ g).val at hx
  change Off (2*((product S*r:ℕ):ZI)) (ρ g).val
  rwa [Nat.cast_mul,mul_comm (product S:ZI),←mul_assoc]

theorem upright [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    [K.fixingSubgroup.Normal] [NumberField L] {δ ω:𝓞 K}
    (sm:Sample k ε m) (he:Intertwines i ρ) (hc:Continuous ρ)
    (hθ:Visible K.fixingSubgroup S θ) (hK:K.fixingSubgroup.index=2)
    (hop:IsOpen (K.fixingSubgroup : Set GI)) (hz:Separated ρ F)
    (hl:First.Cut ρ (Tame.bit ρ θ) L)
    (hd:q.Prime) (hm:q%16=7)
    (hδ:δ^2= -(q:𝓞 K)) (hw:2*ω=1+δ)
    (hb:K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ))
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hs:divisors (m.den*m.num.natAbs)⊆S)
    (hr:r.Prime) (ho:¬r∣2) (hq:¬r∣q) (hf:¬r∣product S)
    (y:K.fixingSubgroup) (hfr:AbsoluteFrob r y.val) (hv:shave 2 (θ y)=1)
    (hψ:Signed r z ψ) (h₀:Repair.ScalarAt ρ S r F)
    (ha:7≤cutSize r) (hA:AtMatrix K m r S ρ θ ψ F d B R) :
    (X:PS)^(2*Nat.card (OddPlaces L (product S))+16) ∣ Glue.under (edge B.det):=by
  obtain ⟨ht,_,e,l,g,t,_,hr',hB,_⟩:=hA
  let ξ:=qθ ρ θ r
  let v:=Artin.project (ψ.comp ρ)
  let I:=outside ρ r S
  let a:=cutSize r
  let n:=16*a
  let W:=shifts (m:K) (-1) (Artin.project ξ) v I F a a n
  have hseen:Wing.Sees W l:=by
    intro x _ ht' _ hx
    apply (injective_iff_map_eq_zero _).mp hr'.1
    funext j
    change l j.1 ((T^j.2.val) x)=0
    change T x=0 at ht'
    rcases Nat.eq_zero_or_pos j.2.val with h|h
    · rw [h,pow_zero];exact hx _
    obtain ⟨u,hu⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hu,pow_succ,mul_apply_eq_comp,ht',map_zero,map_zero]
  have hi:∀j u,Wing.row W l (B j) u=0:=by
    rw [hB]
    exact fun j u=>sheet_relation l hr' j u
  have hx:Continuous ξ:=(shave_cont _).comp (hθ.1.comp hc)
  have ho':∀w∈I,ξ w=1:=by
    intro w hw
    change shave _ (θ (ρ w))=1
    rw [(directions hw hθ hψ).1,map_one]
  have h₈:1+8≤height r:=by omega
  have hm':(m:K)≠0:=Rat.cast_ne_zero.mpr sm.gates.1.ne'
  have hl':(m:K)≠1:=by exact_mod_cast sm.gates.2.1.ne
  have hd':(-1:K)≠0:=neg_ne_zero.mpr one_ne_zero
  obtain ⟨κ,hκ⟩:=cuts_exists hm'
  obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (ι K (m:K)) (by decide:0<2)
  have hf':∀w∈I,bits κ w=0:=outside_trivial sm.gates.1 he hs hκ
  obtain ⟨f⟩:=scalar_inside h₈ hx ho' (outside_away hS) h₀ hf'
  let Z:=Four ξ ρ (product S*r) F
  have ha':0<a:=by dsimp only [a];omega
  let φ:=fun x:Z×Z=>launch hm' hl' hd' hu h₈ hκ (f x) v n ha' ha
  have hi':Function.Injective φ:=(launch_inj hm' hl' hd' hu h₈ hκ v n ha' ha).comp f.injective
  have h₂:∀x,(2:ℕ) • φ x=0:=fun x=>launch_two hm' hl' hd' hu h₈ hκ (f x) v n ha' ha
  have hU:∀x,W.U (φ x)=0:=fun x=>launch_u hm' hl' hd' hu h₈ hκ (f x) v n ha' ha
  let _:Finite (Z×Z):=Volume.finite W l hseen φ hi' h₂ hU
  let _:Finite Z:=Finite.of_injective (fun x:Z=>(x,x)) (fun _ _ hh=>congrArg Prod.fst hh)
  let _:Finite (Tame.Scalar 3 (series (Tame.dir ρ θ (height r))) ρ (product S*r) F):=‹Finite Z›
  have hc':2^(Nat.card (OddPlaces L (product S))+8)≤Nat.card Z:=
    Quartet.actual_size he hc hθ hK hop hz (by omega:2≤height r) hl hd hm hδ hw hb
      (prod_good hS).1 hr ho hq hf y hfr hv
  refine Volume.bound W l hseen φ hi' h₂ hU ?_ B hi
  rw [Nat.card_prod,show 2*Nat.card (OddPlaces L (product S))+16=
    (Nat.card (OddPlaces L (product S))+8)+(Nat.card (OddPlaces L (product S))+8) by omega,
    pow_add]
  exact Nat.mul_le_mul hc' hc'

end ReciprocalSums.DescentCohomology.Starboard
end

/-!
# Honest horizontal order on the very matrix used for the central bound

At no point is an equidimensional different Selmer model substituted.
The only probe data are the signed rows, exact strict control and stable
towers on the selected sequence of auxiliary primes. The scalar Euler
estimate is inferred over the same quadratic field at the same place.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Starboard
open ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Tower ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Stage ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.DescentCohomology.First (Separated OddPlaces)
open ReciprocalSums.DescentCohomology.Centre (Readers Detailed full_readers)
open ReciprocalSums.DescentCohomology.Wires
open ReciprocalSums.EllipticCurves.Horizontal (edgeOrder edge)
open PowerSeries Filter NumberField ReciprocalSums.TameSymbols
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ:Quad ℚ} {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {m ε:ℚ} {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {S:Finset ℕ} {F:cutField χ→+*ℚ_[2]}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {p q d k N:ℕ} {r:ℕ→ℕ}
    {φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r j))}
    {V:Ultrafilter ℕ} {v:ℕ→(cutField χ).fixingSubgroup}
    {L:IntermediateField ℚ AA} [NumberField L]

def Passage (m:ℚ) (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup) (S:Finset ℕ)
    (θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:cutField χ→+*ℚ_[2])
    (r:ℕ→ℕ) (φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r j)))
    (V:Ultrafilter ℕ) (N b:ℕ) : Prop :=
  ∃d≤N,∃(M:ℕ→Mat d) (B:Mat d) (R:ℕ→Set (Mat d))
      (l:∀j,Readers m ρ S θ (r j) (φ j) F d),
      (∀ᶠ j in V,Detailed (K:=cutField χ) l M j) ∧
      (∀ᶠ j in V,AtMatrix (cutField χ) m (r j) S ρ θ (φ j) F d (M j) (R j) ∧
        Valid (R j) (M j) ∧ Size m S ρ θ (r j) (φ j) F=(2^cutSize (r j))^(d*(cutSize (r j)+1))) ∧
      Tendsto M V (𝓝 B) ∧ Nine.residual B.det=X^d ∧
      PowerSeries.map (IsLocalRing.residue ℤ_[2]) (constantCoeff B.det)≠0 ∧
      Repair.FullRows V R=Set.range (fun Q:Mat d=>Q*B) ∧
      ↑(b+16:ℕ)≤edgeOrder (edge B.det)

theorem passage [Fintype (OddPlaces L (product S))]
    (h₂:(2:ℤ_[2])∈IsLocalRing.maximalIdeal ℤ_[2])
    (sm:Sample k ε m) (he:Intertwines i ρ) (hc:Continuous ρ)
    (hθ:Visible (cutField χ).fixingSubgroup S θ)
    (hz:Separated ρ F) (hl:First.Cut ρ (Tame.bit ρ θ) L)
    (hq:q.Prime) (hm:q%16=7) (hq7:7<q) (hχ:Cuts (-(q:ℚ)) χ)
    (hδ': letI := cut_number_field hχ
          ∃δ ω:𝓞 (cutField χ),δ^2= -(q:𝓞 (cutField χ)) ∧ 2*ω=1+δ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hs:divisors (m.den*m.num.natAbs)⊆S)
    (hB:divisors (bad m) ⊆ S)
    (hr:Tendsto r V atTop) (ha:Tendsto (fun j=>cutSize (r j)) V atTop)
    (hv:∀ᶠ j in V,(r j).Prime ∧ AbsoluteFrob (r j) (v j).val ∧ shave 3 (θ (v j))=Multiplicative.ofAdd 4)
    (hR:letI := cut_number_field hχ
        ∀ᶠ j in V,(∃z:(cutField χ).fixingSubgroup,Signed (r j) z (φ j)) ∧
          StrictControl m ρ (r j) S ((φ j).comp ρ) ∧
          Towers (cutField χ) N m (r j) S ρ θ (φ j)) :
    Passage m ρ S θ F r φ V N (Fintype.card (Cycle.Axis L (product S))) := by
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K:=cutField χ
  obtain ⟨δ,ω,hδ,hw⟩:=hδ'
  have ho : IsOpen (K.fixingSubgroup : Set GI) := by
    rw [show K.fixingSubgroup=cutGroup χ from cut_fixing χ]
    exact cut_open χ
  have hK : K.fixingSubgroup.index=2 := by
    rw [←IntermediateField.finrank_eq_fixingSubgroup_index]
    exact cut_degree hχ
  have hdz : (algebraMap (𝓞 K) ZI δ)^2= -(q:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  have heq : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ) :=
    (cut_fixing χ).trans (cut_base hχ hdz).symm
  letI : K.fixingSubgroup.Normal := by
    rw [show K.fixingSubgroup=cutGroup χ from cut_fixing χ]
    unfold cutGroup
    infer_instance
  have hprod := (prod_good hS).1
  have h:=Repair.true_limit hq hm hq7 hχ sm he hc hS hB hθ ha
    (hv.mono fun _ hi=>hi.1.ne_zero) φ F hR
  obtain ⟨d,hd,M,B,R,hA,hM,_,_,hx,hb,_,_,hf⟩:=h
  obtain ⟨l,hrd⟩:=Centre.readers (hA.mono fun _ hi=>⟨hi.1,hi.2.2⟩)
  refine ⟨d,hd,M,B,R,l,hrd,hA,hM,hx,hb,hf,Station.carry_low h₂ hM ?_⟩
  rw [show Fintype.card (Cycle.Axis L (product S))=2*Nat.card (OddPlaces L (product S)) by
    change Fintype.card (Bool × OddPlaces L (product S))=_
    rw [Fintype.card_prod,Fintype.card_bool,Nat.card_eq_fintype_card]]
  filter_upwards [hA,hv,hR,ha.eventually (eventually_ge_atTop 7),
    hr.eventually (eventually_gt_atTop q),hr.eventually (eventually_gt_atTop (product S)),
    hr.eventually (eventually_gt_atTop 2)] with j hj hfr hRj h7 hjq hjs hj2
  obtain ⟨z,hz'⟩:=hRj.1
  have ht:=Repair.actual_scalar hq hm hq7 hχ he hc hS hfr.1.ne_zero F
  exact upright sm he hc hθ hK ho hz hl hq hm hδ hw heq hS hs hfr.1
    (Nat.not_dvd_of_pos_of_lt (by decide) hj2) (Nat.not_dvd_of_pos_of_lt hq.pos hjq)
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hprod) hjs)
    (v j) hfr.2.1 (Tip.fourth hfr.2.2) hz' ht h7 hj.1

end ReciprocalSums.DescentCohomology.Starboard
end
