import ReciprocalSums.DescentCohomology.CTBalance
import ReciprocalSums.DescentCohomology.CTTariff
import ReciprocalSums.DescentCohomology.CTBell
import ReciprocalSums.DescentCohomology.CTOverhead
import ReciprocalSums.DescentCohomology.CTCarrier
import ReciprocalSums.DescentCohomology.CTAnchor
import ReciprocalSums.DescentCohomology.CTBanks
import ReciprocalSums.Descent.LocalOdd

/-!
# The finite-width contradiction, at the actual two dyadic branches.
The ordinary and strict labels are for exactly the same global cut,
row, clock, auxiliary prime, support and exponent.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.WeilPairing.Clock FiniteRow ReciprocalSums.EllipticCurves.Center.Receiver Tube
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K}
    {I:Set (Γ K)} {t:Γ K→ℕ} {x y:Row m} {n e b r:ℕ}

lemma Pledge.add (hx:Pledge I t n e x) (hy:Pledge I t n e y) : Pledge I t n e (x+y):=by
  have hn:=hy.sub (hy.scale 2)
  rw [two_smul,show y-(y+y)= -y by abel] at hn
  simpa only [sub_neg_eq_add] using hx.sub hn

lemma Pledge.step (hx:Pledge I t n e x) (q:ℕ) :
    Pledge I t n e (move m q x):=by
  refine ⟨⟨fun g hg=>⟨fun i hi=>(hx.ready.support g hg).tail (i+q) (by omega),
    fun i=>(hx.ready.support g hg).kill (i+q)⟩,
    fun j=>hx.ready.loc (j+q),?_⟩,?_⟩
  · intro g hg h hh
    funext i
    change x (g*h) (i+q)=skew m t n g (fun j=>x h (j+q)) i+x g (i+q)
    rw [hx.ready.law g hg h hh,Pi.add_apply,skew_apply,skew_apply]
    simp only [add_right_comm i q]
  intro g hg
  funext i
  exact congrFun (hx.clean g hg) (i+q)

lemma Pledge.blade (hx:Pledge I t n e x) (u:Fin b→Index r) :
    Pledge I t n e (blades m u x):=by
  change Pledge I t n e (∑i:Fin b,(u i).val • move m i.val x)
  generalize (Finset.univ:Finset (Fin b))=S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa only [zero_smul] using hx.scale 0
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hx.step i.val).scale (u i).val).add ih

local notation "k" => ℚ_[2]
lemma native_blades {m:ℚ} {t:Γ k→ℕ} {h:ℕ} {x:Row (m:k)}
    (hx:x∈Native m t h n e) (hh:e+n≤h) (u:Fin b→Index r) :
    blades (m:k) u x∈Native m t h n e:=by
  change (∑i:Fin b,(u i).val • move (m:k) i.val x)∈Native m t h n e
  exact AddSubgroup.sum_mem _ (fun i _=>AddSubgroup.nsmul_mem _ (Native.step hx hh i.val) _)

lemma Settled.blade {m:ℚ} {χ:Quad ℚ} {S:Finset ℕ} {p h:ℕ}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {T:Γ (cutField χ)→ℕ} {X:Row (m:cutField χ)}
    (hx:Settled m ρ p S T F F' h n e X) (hh:e+n≤h) (u:Fin b→Index r) :
    Settled m ρ p S T F F' h n e (blades (m:cutField χ) u X):=
  ⟨hx.hold.blade u,by rw [blades_local];exact native_blades hx.left hh u,
    by rw [blades_local];exact native_blades hx.right hh u⟩

/-- Remove a global top wall, keeping the ordinary Kummer indicator
at the remaining first nonzero location. -/
theorem Settled.swing {m ε:ℚ} {χ:Quad ℚ} {S:Finset ℕ} {r h p j:ℕ}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {T U:Γ (cutField χ)→ℕ} {X:Row (m:cutField χ)}
    {g:Γ k} {Z:Points (m:ℂ_[2])→+ℂ_[2]} {L:Points (m:k)→+k}
    {t u:Γ k→*Multiplicative (Index h)}
    (sm:Sample p ε m) (hg:cyclo 2 g)
    (ht:T ∘ resGal F=clock t) (ht':IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hu:T ∘ resGal F'=clock u) (hu':IsLocallyConstant u) (hi':∀σ∈inertia,u σ=1)
    (hZ:NormalLog (m:=m) Z) (hh:e+(n+1+b+1)≤h)
    (hq:quiet (m:cutField χ) (outside ρ r S) T e)
    (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ U T (n+1+b+1) e)
    (hx:Settled m ρ r S T F F' h (n+1+b+1) e X)
    (hv:Valued m L (T ∘ resGal F') (n+1) b e j (locate m F' X))
    {P:Geom (m:cutField χ)} (hp:(2:ℕ)^e • P=0)
    (hz:∀σ,act _ σ P-P=X σ (n+1+b)) :
    ∃Y:Row (m:cutField χ),Settled m ρ r S T F F' h (n+1+b) e Y ∧
      Valued m L (T ∘ resGal F') (n+1) b e (j+4) (locate m F' Y):=by
  obtain ⟨Y,hY,hy⟩:=hq.pulse hd hp hx.hold hz
  have he:∀σ,(X-Y) σ (n+1+b)=0:=fun σ=>(hy.ready.support σ trivial).tail _ le_rfl
  refine ⟨(16:ℕ) • (X-Y),⟨hy.scale _,lower_pay sm hg ht ht' hi hZ hh hx.left hY he,
    lower_pay sm hg hu hu' hi' hZ hh hx.right hY he⟩,?_⟩
  have hw:locate m F' (X-Y)-locate m F' X∈Walls (m:k) (T ∘ resGal F') (n+1+1+b) e:=by
    rw [map_sub,show n+1+1+b=n+1+b+1 by omega,
      show locate m F' X-locate m F' Y-locate m F' X= -locate m F' Y by abel]
    exact AddSubgroup.neg_mem _ (locate_wall F' hY)
  rw [map_nsmul]
  exact (hv.replace hw).scale 4

end ReciprocalSums.DescentCohomology.Bank

namespace ReciprocalSums.DescentCohomology.Centre
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer Bank Bank.FiniteRow ReciprocalSums.DescentCohomology.Dual Artin LocalTwo
open scoped Classical
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {J B K:Type} [Fintype J] [Fintype B] [Field K] [CharZero K]
    {p a b c n N e r j d d₀ w f h q:ℕ} {m ε:ℚ}

theorem leg_pledge {s t:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*k}
    {l:B→Dual.Char (Cell (m:K) (-1) s t I F a d₀ w)}
    {D:(J→O)→ₗ[O](B→O)} (hm:(m:K)≠0) (hl:(m:K)≠1)
    (hp:Complete (K:=K) l) (hN:N≤w+1) {u:J→Index r}
    (hu:leg hm hl e l D u∈lane (m:K) N) :
    Pledge I t N e (leg hm hl e l D u):=by
  let x:=pick (K:=K) l (D (liftKey u))
  change Pledge I t N e (portion hm hl e x)
  refine ⟨⟨fun g _=>⟨hu g,fun j=>?_⟩,portion_loc hm hl e x,?_⟩,portion_off hm hl e x⟩
  · exact congrFun (congrFun (portion_bound hm hl e x) g) j
  intro g _ g' _
  rw [portion_cocycle hm hl (picked hp (D (liftKey u))).1 hN hu,add_comm]

variable {χ:Quad ℚ} {S:Finset ℕ} {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {s T:Γ (cutField χ)→ℕ}
    {l:B→Dual.Char (Cell (m:cutField χ) (-1) s T (outside ρ q S) F' a d₀ w)}
    {D:(J→O)→ₗ[O](B→O)} {L:Points (m:k)→+k}
    {Y:Row (m:cutField χ)}

theorem tally (sm:Sample p ε m) (hm:(m:cutField χ)≠0) (hl:(m:cutField χ)≠1)
    (hp:Complete (K:=cutField χ) l) (he:e≤a)
    (hD:∀x,Fresh x→∃i,PadicInt.toZModPow f (D x i)≠0)
    (hL:IsQLog L)
    (hy:Valued m L (T ∘ resGal F') (n+1) b e j (locate m F' Y))
    (hN:N=n+1+b) (h₀:r+f+(2*N+(c+d)+1)≤e) (h₁:r+(2*(N+1)+c)+j+1≤e)
    (hh:e+N≤h) (hf:Settled m ρ q S T F F' h N e Y)
    (hX:∃φ:(J→Index r)→Fin (2^(e*b)),∀i j',φ i=φ j'→
      Settled m ρ q S T F F' h N e ((2:ℕ)^d • (leg hm hl e l D i-leg hm hl e l D j')))
    (hW:∀Z:((J→Index r)×(Fin (n+2)→Index r))→Row (m:cutField χ),
      (∀i,Settled m ρ q S T F F' h N e (Z i))→
        ∃φ:((J→Index r)×(Fin (n+2)→Index r))→Fin (2^(e*N)),
          ∀i j',φ i=φ j'→(2:ℕ)^c • (Z i-Z j')∈Walls (m:cutField χ) T N e) :
    r*(Fintype.card J+(n+2))≤e*(N+b):=by
  apply charge_size (J:=J) (n:=n)
  exact balanced (Settled m ρ q S T F F' h N e) (Walls (m:cutField χ) T N e)
    (leg hm hl e l D) (fun u=>blades (m:cutField χ) u Y)
    (fun _ _ h₁ h₂=>h₁.sub h₂) hX (hf.blade hh) hW
    (separate sm hm hl hp he hD hL hy hN h₀ h₁)

end ReciprocalSums.DescentCohomology.Centre
end

/-!
# Simultaneous valuation, vertical ordinary tables and an exact top wall
All four statements concern the *same* cocycle over the same cut field
and the two specified places. The assumption of a torsion trace enters
only in producing the global top wall.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.Clock
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open PowerSeries Filter ReciprocalSums.DescentCohomology.Ink
open scoped Classical Topology PowerSeries.WithPiTopology
local notation "k" => ℚ_[2]
local notation "C" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m ε:ℚ} {h r e n K b j w a:ℕ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {b₀:GI} {g:Γ k}
    {ψ:(cutField χ).fixingSubgroup→*Digit h} {s:(cutField χ).fixingSubgroup}
    {ξ:cutGroup χ→*Digit h} {V:Index h→Geom m}
    {l:Points (m:k)→+k} {Z:Points (m:C)→+C} {v:ℕ→L}
    {c:Index h→O} {d:Index h→Geom (m:cutField χ)}

theorem opposite_dual (hρ:Continuous ρ) (hs:Signed r s ψ) (hh:e+n≤h) :
    ReciprocalSums.WeilPairing.Clock.Dual ⊤ (dial (inverse_address ρ ψ)) (dial (ψ.comp ρ)) n e:=by
  have h0:Loc (fun σ=>(inverse_address ρ ψ σ).toAdd):=by
    intro σ
    exact (inverse_near hρ hs σ).mono fun τ ht=>congrArg Multiplicative.toAdd ht
  have hx:ReciprocalSums.WeilPairing.Clock.Dual ⊤ (dial (inverse_address ρ ψ))
      (fun σ=>(-(inverse_address ρ ψ σ).toAdd).val) n e:=by
    apply dual_pair _ hh h0
    intro σ _ τ _
    rw [map_mul]
    rfl
  have he:(fun σ=>(-(inverse_address ρ ψ σ).toAdd).val)=dial (ψ.comp ρ):=by
    funext σ
    change (-(-(ψ (ρ σ)).toAdd)).val=(ψ (ρ σ)).toAdd.val
    rw [neg_neg]
  rwa [he] at hx

private theorem flipped_price
    {t u:Γ k→*Multiplicative (Index h)} {Y f:Index h→Geom (m:k)}
    (sm:Sample K ε m) (hg:cyclo 2 g) (hx:Compatible g v) (hZ:NormalLog (m:=m) Z) (hl:IsQLog l)
    (ht:IsLocallyConstant u) (hi:∀σ∈inertia,t σ=1) (hu:∀σ,u σ=(t σ)⁻¹)
    (hy:Shift t Y)
    (hb:Billed (m:=m) g (v h) h t Z Y (fun i=>(c i:k)))
    (hh:e+1+(n+1+b)≤h) (hj:j≤e+1)
    (hf:(2:ℕ)^e • f=mark g ∘ (fun i=>Y (-i)))
    (hc:Digits e b j (fun i=>c (-i))) :
    paint (m:k) (clock u) h (n+1+b) f ∈ Native m (clock u) h (n+1+b) e ∧
      Valued m l (clock u) n b e j (paint (m:k) (clock u) h (n+1+b) f) := by
  have hp := counter_paid (m:=m) (d:=f) (V:=Y) hg hi hu hy hf
  have hu' : ∀σ∈inertia,u σ=1 := fun σ hσ => by rw [hu,hi σ hσ,inv_one]
  have hp' := counter_bill (m:=m) (V:=Y) (c:=fun i=>(c i:k)) hu hb
  have henc : Encodes (m:=m) g (v h) h u Z ((2:ℕ)^e • f) (fun i=>(c (-i):k)) := by
    rw [hf]
    exact hp'
  exact ⟨⟨f,hp,rfl⟩,priced_point (d:=f) (c:=fun i=>c (-i)) sm hg hx ht hu'
    hZ hl hh hj hp henc hc⟩

theorem paid_left (sm:Sample K ε m) (he:Intertwines i ρ) (hρ:Continuous ρ)
    (ha:Aligned i F b₀) (hχ:LocalTwo.Splits χ)
    (hs:Signed r s ψ) (hr:Odd r)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀u:cutGroup χ,∀j,act m u.val (V j)=V (j+(ξ u).toAdd))
    (hg:cyclo 2 g) (hx:Compatible g v) (hZ:NormalLog (m:=m) Z) (hl:IsQLog l)
    (hb:Billed (m:=m) g (v h) h (branchMap hχ b₀ ξ) Z (branchAt m b₀ ∘ V) (fun i=>(c i:k)))
    (hh:e+1+(n+1+b)≤h) (hj:j≤e+1)
    (hd:(2:ℕ)^e • d=tuned i (-(local_axis ρ ψ F g).toAdd) V)
    (hc:Digits e b j (fun i=>c (-i))) :
    let U:=dial (inverse_address ρ ψ)
    let D:=paint (m:cutField χ) U h (n+1+b) d
    locate m F D ∈ Native m (U ∘ resGal F) h (n+1+b) e ∧
      Valued m l (U ∘ resGal F) n b e j (locate m F D):=by
  intro U D
  let t:=local_axis ρ ψ F
  let u:=t⁻¹
  let Y:=branchAt m b₀ ∘ V
  let f:=place m F ∘ d
  have ht:t=branchMap hχ b₀ ξ:=axis_at he ha hχ hv
  have hu:∀σ,u σ=(t σ)⁻¹:=fun _=>rfl
  have hi:∀σ∈inertia,t σ=1:=fun σ hσ=>axis_tame he ha hs hr σ hσ
  have hv':Shift t Y:=by
    intro σ i
    rw [ht]
    exact (branch_move b₀ σ (V i)).symm.trans
      (congrArg (branchAt m b₀) (hV ⟨_,cut_send hχ b₀ σ⟩ i))
  have hf:(2:ℕ)^e • f=mark g ∘ (fun i=>Y (-i)):=by
    have h':(2:ℕ)^e • f=place m F ∘ ((2:ℕ)^e • d):=by
      funext i
      exact (map_nsmul (place m F) ((2:ℕ)^e) (d i)).symm
    rw [h',hd]
    exact tuned_at he ha hχ hv hV g
  have hbill : Billed (m:=m) g (v h) h t Z Y (fun i=>(c i:k)) := by
    rw [ht]
    exact hb
  have hd' : locate m F D = paint (m:k) (U ∘ resGal F) h (n+1+b) f := tone_at F U _ d
  have ht' : U ∘ resGal F = clock u := rfl
  rw [hd',ht']
  exact flipped_price (Y:=Y) (f:=f) (c:=c) sm hg hx hZ hl
    (axis_near hρ hs F).2 hi hu hv' hbill hh hj hf hc

theorem paid_right (he:Intertwines i ρ) (ha:Aligned i F' b₀)
    (hs:Signed r s ψ) (hr:Odd r)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀u:cutGroup χ,∀j,act m u.val (V j)=V (j+(ξ u).toAdd))
    (hg:cyclo 2 g) (hh:e+n≤h) {a:Index h}
    (hd:(2:ℕ)^e • d=tuned i a V) :
    let U:=dial (inverse_address ρ ψ)
    locate m F' ((2:ℕ)^(4*n) • paint (m:cutField χ) U h n d) ∈
      Native m (U ∘ resGal F') h n e:=by
  intro U
  rw [map_nsmul,tone_at]
  refine overhead (t:=(local_axis ρ ψ F')⁻¹) hg ?_ hh (lifted_at he hv hV hd F')
  intro σ hσ
  change (local_axis ρ ψ F' σ)⁻¹=1
  rw [axis_tame he ha hs hr σ hσ,inv_one]

theorem reverse_digits {V:Ultrafilter ℕ} {height:ℕ→ℕ}
    {C₀:∀i,Index (height i)→O} {f:Tape}
    (hh:Tendsto height V atTop) (hc:Tendsto (fun i=>ReciprocalSums.DescentCohomology.Ink.stamp (C₀ i)) V (𝓝 f))
    (ho:order (up f)=↑b) :
    ∃j:ℕ,∀e:ℕ,∀ᶠ i in V,Digits e b j (fun t=>C₀ i (-t)):=by
  exact leading_digits (C₀:=fun i t=>C₀ i (-t)) (turn_limit hh (a:=C₀) hc)
    ((ReciprocalSums.EllipticCurves.Center.Window.order_reverse f).trans ho)


theorem opposite_at (he:Intertwines i ρ) (hs:Signed r s ψ) (hf:F≠F') :
    dial (ψ.comp ρ) ∘ resGal F'=dial (inverse_address ρ ψ) ∘ resGal F:=by
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨b,hb⟩:=align i F'
  let z:=b⁻¹*a
  have hz:z∉(cutField χ).fixingSubgroup:=by
    rw [cut_fixing]
    change χ (b⁻¹*a)≠1
    rw [map_mul,map_inv,Ne,inv_mul_eq_one]
    exact (ha.sign hb hf).symm
  funext σ
  have hu:=hs.2.2.2 z hz (ρ (resGal F σ)) (ρ (resGal F' σ)) (by
    rw [←ha.restrict he,←hb.restrict he]
    dsimp [z]
    group)
  exact congrArg (fun x:Digit h=>x.toAdd.val) hu

theorem opposite_point (sm:Sample K ε m) (he:Intertwines i ρ) (hρ:Continuous ρ)
    (ha:Aligned i F b₀) (hχ:LocalTwo.Splits χ)
    (hs:Signed r s ψ) (hr:Odd r) (hB:divisors (Geometry.bad m)⊆S)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀u:cutGroup χ,∀j,act m u.val (V j)=V (j+(ξ u).toAdd))
    (hg:cyclo 2 g) (hx:Compatible g v) (hZ:NormalLog (m:=m) Z) (hl:IsQLog l)
    (hb:Billed (m:=m) g (v h) h (branchMap hχ b₀ ξ) Z (branchAt m b₀ ∘ V) (fun i=>(c i:k)))
    (hh:e+1+(n+1+b)≤h) (hj:j≤e+1) (hc:Digits e b j (fun i=>c (-i)))
    (ho:Odd a) (ht:a • ((2:ℕ)^w • ∑j,V j)=0) (F':cutField χ→+*k) :
    let U:=dial (inverse_address ρ ψ)
    ∃D:Row (m:cutField χ),
      Settled m ρ r S U F F' h (n+1+b) e D ∧
      Valued m l (U ∘ resGal F) n b e (j+(4*(n+1+b)+w)) (locate m F D) ∧
      ∃Q:Geom (m:cutField χ),(2:ℕ)^e • Q=0 ∧
        ∀σ,D σ (n+b)=act _ σ Q-Q:=by
  intro U
  let a₀:=-(local_axis ρ ψ F g).toAdd
  obtain ⟨d,hd⟩:=lifted sm e (tuned i a₀ V)
  let D:=paint (m:cutField χ) U h (n+1+b) d
  have hv':∀σ j,act (m:cutField χ) σ (((2:ℕ)^e • d) j)=
      ((2:ℕ)^e • d) (j+(inverse_address ρ ψ σ).toAdd):=by
    rw [hd]
    exact tuned_shift he hv hV a₀
  have hN:e+(n+1+b)≤h:=by omega
  have hp:Pledge (outside ρ r S) U (n+1+b) e D:=
    ⟨tone hN (inverse_near hρ hs) hv', outside_tone sm he hB hs d hv' _⟩
  obtain ⟨h₁,h₂⟩:=paid_left sm he hρ ha hχ hs hr hv hV hg hx hZ hl hb hh hj hd hc
  obtain ⟨b₁,ha'⟩:=align i F'
  have hb':=paid_right he ha' hs hr hv hV hg hN hd
  let N:=n+1+b
  have hD:Settled m ρ r S U F F' h N e ((2:ℕ)^(4*N) • D):=
    ⟨hp.scale _,by rw [map_nsmul];exact AddSubgroup.nsmul_mem _ h₁ _,hb'⟩
  refine ⟨(2:ℕ)^(4*N+w) • D,?_,?_,?_⟩
  · rw [Nat.add_comm (4*N) w,pow_add,mul_smul]
    exact hD.scale _
  · rw [map_nsmul]
    exact h₂.scale _
  have hsum:(2:ℕ)^e • (∑j,d j)=∑j,tuned i a₀ V j:=by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _=>congrFun hd j)
  have hk:a • ((2:ℕ)^(4*N+w) • ((2:ℕ)^e • ∑j,d j))=0:=by
    rw [hsum,pow_add,mul_smul,smul_comm a ((2:ℕ)^(4*N)),tuned_killed i a₀ ht,smul_zero]
  have hq:∀σ,act (m:cutField χ) σ ((2:ℕ)^e • ∑j,d j)=((2:ℕ)^e • ∑j,d j):=by
    rw [hsum]
    exact tuned_total he hv hV a₀
  have heq:D=paint (m:cutField χ) U h (n+b+1) d:=by
    unfold D
    rw [show n+1+b=n+b+1 by omega]
  rw [heq]
  exact still_tip _ _ (n+b) _ _ ho hk hq


end ReciprocalSums.DescentCohomology.Bank.FiniteRow
end

/-!
# The two genuine finite labels on one signed window
The table supplying the ordinary label at the strict dyadic foot is
the conjugate of the original table, not a new choice of CM data.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.Clock
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "C" => ℂ_[2]
variable {χ:Quad ℚ} {m ε:ℚ} {h r e n K b j c d:ℕ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {b₀:GI} {g:Γ k}
    {ψ:(cutField χ).fixingSubgroup→*Digit h} {s:(cutField χ).fixingSubgroup}
    {l:Points (m:k)→+k} {Z:Points (m:C)→+C}
    {D:Row (m:cutField χ)}

theorem second_table (sm:Sample K ε m) (hd:0<d) (hχ:Cuts (-(d:ℚ)) χ)
    (he:Intertwines i ρ) (hρ:Continuous ρ) (hf:F≠F')
    (hs:Signed r s ψ) (hr:Odd r) (hB:divisors (Geometry.bad m)⊆S)
    (hg:cyclo 2 g) (hZ:NormalLog (m:=m) Z)
    (hh:e+(n+1+b+1)≤h)
    (hD:Settled m ρ r S (dial (inverse_address ρ ψ)) F F' h (n+1+b+1) e D)
    (hv:Valued m l ((dial (inverse_address ρ ψ)) ∘ resGal F) (n+1) b e j (locate m F D))
    (ht:∃P:Geom (m:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,D σ (n+1+b)=act _ σ P-P) :
    ∃Y:Row (m:cutField χ),Settled m ρ r S (dial (ψ.comp ρ)) F F' h (n+1+b) e Y ∧
      Valued m l ((dial (ψ.comp ρ)) ∘ resGal F') (n+1) b e (j+4) (locate m F' Y):=by
  have hn:-(d:ℚ)<0:=neg_neg_of_pos (by exact_mod_cast hd)
  obtain ⟨Y,hY,hO,h₂,h₁,hW⟩:=mirror hn hχ he hρ hf hs hD.hold.ready hD.hold.clean
  obtain ⟨P,hP,hp⟩:=hW ht
  have hc:(dial (ψ.comp ρ)) ∘ resGal F'=(dial (inverse_address ρ ψ)) ∘ resGal F:=opposite_at he hs hf
  have hc':(dial (ψ.comp ρ)) ∘ resGal F=(dial (inverse_address ρ ψ)) ∘ resGal F':=opposite_at he hs hf.symm
  have hw:locate m F Y-locate m F' D∈Walls (m:k) ((dial (ψ.comp ρ)) ∘ resGal F) (n+1+b+1) e:=h₁
  have hS:Settled m ρ r S (dial (ψ.comp ρ)) F F' h (n+1+b+1) e Y:=by
    refine ⟨⟨hY,hO⟩,?_,?_⟩
    · have hv':=Native.wall m ((dial (ψ.comp ρ)) ∘ resGal F) hh hw
      rw [hc'] at hv' ⊢
      have hleft:=(Native _ _ _ _ _).add_mem hv' hD.right
      rwa [sub_add_cancel] at hleft
    rw [hc,h₂]
    exact hD.left
  have hz:Valued m l ((dial (ψ.comp ρ)) ∘ resGal F') (n+1) b e j (locate m F' Y):=by
    rw [hc,h₂]
    exact hv
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨a',ha'⟩:=align i F'
  exact Settled.swing (T:=dial (ψ.comp ρ)) (U:=dial (inverse_address ρ ψ))
    (t:=local_axis ρ ψ F) (u:=local_axis ρ ψ F') sm hg
    rfl (axis_near hρ hs F).1 (axis_tame he ha hs hr)
    rfl (axis_near hρ hs F').1 (axis_tame he ha' hs hr)
    hZ hh (quiet_signed sm he hB hs _) (opposite_dual hρ hs hh) hS hz hP
    (fun σ=>(hp σ).symm)

def meter_cost (n b c j:ℕ):ℕ:=(j+4*b+7)*(n+1)+6*b+(n+1+b)*c^2

theorem first_labels [Fact r.Prime] (sm:Sample K ε m) (hd:0<d)
    (hχ:Cuts (-(d:ℚ)) χ) (he:Intertwines i ρ) (hρ:Continuous ρ) (hf:F≠F')
    (hs:Signed r s ψ) (hr:Odd r) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hg:cyclo 2 g) (hZ:NormalLog (m:=m) Z) (hl:IsQLog l)
    (hc:Ceiling m χ S r c) (hh:e+(n+1+b)≤h)
    (hD:Settled m ρ r S (dial (inverse_address ρ ψ)) F F' h (n+1+b) e D)
    (hv:Valued m l ((dial (inverse_address ρ ψ)) ∘ resGal F) n b e j (locate m F D))
    {I:Type} (X:I→Row (m:cutField χ))
    (hX:∀i,Pledge (outside ρ r S) (dial (ψ.comp ρ)) (n+1+b) e (X i))
    (hF:∀i,locate m F' (X i)∈Walls (m:k) ((dial (ψ.comp ρ)) ∘ resGal F') (n+1+b) e) :
    ∃φ:I→Fin (2^(e*b)),∀u v,φ u=φ v→
      Settled m ρ r S (dial (ψ.comp ρ)) F F' h (n+1+b) e
        ((2:ℕ)^(meter_cost n b c j) • (X u-X v)):=by
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨Y,hY,hm,Q,P,hQ,hp,hq⟩:=hv
  have hval:(1/2:ℝ)^(j+4*b)≤‖l ((16:ℕ)^b • P)‖:=by
    rw [show (16:ℕ)^b=2^(4*b) by rw [pow_mul];rfl,map_nsmul,nsmul_eq_mul,norm_mul,
      Nat.cast_pow,Nat.cast_ofNat,norm_pow,FiveTermTwo.norm_two,pow_add,mul_comm ((1/2:ℝ)^j)]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hroot:(2:ℕ)^e • ((16:ℕ)^b • Q)=base (m:k) ((16:ℕ)^b • P):=by
    rw [smul_comm _ _ Q,hQ,base_scale]
  have hpoint (σ:Γ k) :
      ((16:ℕ)^b • (locate m F D-Y)) σ n=act (m:k) σ ((16:ℕ)^b • Q)-(16:ℕ)^b • Q:=by
    change (16:ℕ)^b • ((locate m F D-Y) σ n)=actHom (m:k) σ _-_
    rw [hq,map_nsmul,smul_sub]
    rfl
  have co:Binary.Compass.Covers χ S r c m sm.gates.1.ne' sm.gates.2.1.ne:=by
    apply Binary.Compass.of_prices sm
    intro q _ ho hq
    exact hc q (Or.symm (Finset.mem_insert.mp hq)) ho
  have hoop (σ:Γ k):(local_axis ρ ψ F σ).toAdd+((local_axis ρ ψ F)⁻¹ σ).toAdd=0:=
    add_neg_cancel _
  obtain ⟨φ,hφ⟩:=meter (T:=dial (ψ.comp ρ)) (U:=dial (inverse_address ρ ψ))
    (t:=local_axis ρ ψ F) (u:=(local_axis ρ ψ F)⁻¹)
    he hρ hd hχ hS sm co hf (direct_dual hρ hs hh) hD.hold.ready hD.hold.clean
    rfl rfl hg (axis_near hρ hs F).1 (axis_near hρ hs F).2 hoop
    (axis_tame he ha hs hr) hZ hh hD.left hY hm hl hval hroot hpoint
    X (fun u=>(hX u).ready) (fun u=>(hX u).clean) hF
  refine ⟨φ,fun u v huv=>⟨((hX u).sub (hX v)).scale _,?_,?_⟩⟩
  · rw [map_nsmul]
    exact hφ u v huv
  rw [map_nsmul,map_sub]
  exact AddSubgroup.nsmul_mem _ (Native.wall m _ hh
    (AddSubgroup.sub_mem _ (hF u) (hF v))) _

end ReciprocalSums.DescentCohomology.Bank.FiniteRow
end
