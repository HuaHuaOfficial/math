import ReciprocalSums.DescentCohomology.CTPortage
import ReciprocalSums.DescentCohomology.CTBay
import ReciprocalSums.Descent.LocalAugment
/-! # Quantitative upper bound for ordinary rows at fixed width
One last coefficient costs one 2^e-label. Its primitive is removed
by a legitimate current-precision wall. Dropping one width on both
dyadic branches consumes one shared factor 16, never one per prime.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.WeilPairing.Clock FiniteRow ReciprocalSums.EllipticCurves.Center.Receiver Tube
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "K₂" => ℂ_[2]
variable {χ:Quad ℚ} {m ε:ℚ} {S:Finset ℕ} {r n e p c ℓ h:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k}
    {T U:Γ (cutField χ)→ℕ}
    {X Y:Row (m:cutField χ)}
    {t u:G₂→*Multiplicative (Index h)}

structure Settled (m:ℚ) (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup)
    (r:ℕ) (S:Finset ℕ) (T:Γ (cutField χ)→ℕ)
    (F F':cutField χ→+*k) (h n e:ℕ) (X:Row (m:cutField χ)) : Prop where
  hold : Pledge (outside ρ r S) T n e X
  left : locate m F X ∈ Native m (T ∘ resGal F) h n e
  right : locate m F' X ∈ Native m (T ∘ resGal F') h n e

lemma Settled.sub (hx:Settled m ρ r S T F F' h n e X)
    (hy:Settled m ρ r S T F F' h n e Y) : Settled m ρ r S T F F' h n e (X-Y):=
  ⟨hx.hold.sub hy.hold, by rw [map_sub];exact AddSubgroup.sub_mem _ hx.left hy.left,
    by rw [map_sub];exact AddSubgroup.sub_mem _ hx.right hy.right⟩

lemma Settled.scale (hx:Settled m ρ r S T F F' h n e X) (b:ℕ) :
    Settled m ρ r S T F F' h n e (b • X):=
  ⟨hx.hold.scale b,by rw [map_nsmul];exact (Native _ _ _ _ _).nsmul_mem hx.left _,
    by rw [map_nsmul];exact (Native _ _ _ _ _).nsmul_mem hx.right _⟩

variable {g:G₂} {Z:Points (m:K₂)→+K₂}

lemma quiet_signed (sm:Sample p ε m) (he:Intertwines i ρ)
    (hB:divisors (Geometry.bad m)⊆S)
    {a:(cutField χ).fixingSubgroup} {ψ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Digit h}
    (hψ:Signed r a ψ) (e:ℕ) :
    quiet (m:cutField χ) (outside ρ r S) (fun σ=>(ψ (ρ σ)).toAdd.val) e:=by
  intro σ hσ
  constructor
  · obtain ⟨Q,hQ,hv,hg⟩:=hσ.1
    have hh:ψ (ρ σ)=1:=hψ.2.2.1 _ ⟨Q,hQ,fun w=>hv (Q.mul_mem_left _ w),hg⟩
    change (ψ (ρ σ)).toAdd.val=0
    rw [hh]
    exact ZMod.val_zero
  intro P hP
  obtain ⟨x,rfl⟩:=(here_exact i m).surjective P
  rw [←here_act he]
  rcases Geometry.outside_prime hσ with h|⟨q,hq,h2,ho,hI⟩
  · rw [h,act_one]
  let _:Fact q.Prime:=⟨hq⟩
  have hb:¬q∣Geometry.bad m:=fun hh=>ho (hB (Finset.mem_erase.mpr
    ⟨fun eq=>h2 (dvd_of_eq eq),Nat.mem_primeFactors.mpr ⟨hq,hh,Geometry.bad_ne sm⟩⟩))
  have hx:(2:ℕ)^e • x=0:=(here_exact i m).injective (by rw [map_nsmul,hP,map_zero])
  rw [Geometry.at_odd sm h2 hb hI x hx]

lemma lower_pay (sm:Sample p ε m) (hg:cyclo 2 g)
    (ht:T ∘ resGal F=clock t) (ht':IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hZ:NormalLog (m:=m) Z) (hh:e+(n+1)≤h)
    (hx:locate m F X∈Native m (T ∘ resGal F) h (n+1) e)
    (hw:Y∈Walls (m:cutField χ) T (n+1) e) (hy:∀σ,(X-Y) σ n=0) :
    locate m F ((16:ℕ) • (X-Y))∈Native m (T ∘ resGal F) h n e:=by
  have hw':=Native.wall m (T ∘ resGal F) hh (locate_wall F hw)
  rw [map_nsmul,map_sub,ht]
  rw [ht] at hx hw'
  refine Native.drop sm hg ht' hi hZ hh ((Native _ _ _ _ _).sub_mem hx hw') ?_
  intro σ
  rw [←map_sub]
  change place m F ((X-Y) (resGal F σ) n)=0
  rw [hy,map_zero]

lemma Settled.reduce (sm:Sample p ε m) (hg:cyclo 2 g)
    (ht:T ∘ resGal F=clock t) (ht':IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hu:T ∘ resGal F'=clock u) (hu':IsLocallyConstant u) (hi':∀σ∈inertia,u σ=1)
    (hZ:NormalLog (m:=m) Z) (hh:e+(n+1)≤h)
    (hx:Settled m ρ r S T F F' h (n+1) e X)
    (hq:quiet (m:cutField χ) (outside ρ r S) T e) (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ U T (n+1) e)
    {P:Geom (m:cutField χ)} (hp:(2:ℕ)^e • P=0)
    (hz:∀σ,act (m:cutField χ) σ P-P=X σ n) :
    ∃Y:Row (m:cutField χ),Y∈Walls (m:cutField χ) T (n+1) e ∧
      Settled m ρ r S T F F' h n e ((16:ℕ) • (X-Y)):=by
  obtain ⟨Y,hY,ha⟩:=hq.pulse hd hp hx.hold hz
  have hy (σ:Γ (cutField χ)):(X-Y) σ n=0:=(ha.ready.support σ trivial).tail _ le_rfl
  exact ⟨Y,hY,ha.scale _,lower_pay sm hg ht ht' hi hZ hh hx.left hY hy,
      lower_pay sm hg hu hu' hi' hZ hh hx.right hY hy⟩

def full_cost (c n:ℕ):ℕ:=(8+c^2)*n

lemma chain_cost {A:Type} [AddCommGroup A] (H:AddSubgroup A)
    (x y:A)
    (hx:(2:ℕ)^(full_cost c n) • ((16:ℕ) • ((2:ℕ)^(4+c^2) • x-y))∈H)
    (hy:y∈H) : (2:ℕ)^(full_cost c (n+1)) • x∈H:=by
  have hz:=H.add_mem hx (H.nsmul_mem (H.nsmul_mem hy 16) ((2:ℕ)^(full_cost c n)))
  rw [←smul_add,←smul_add,sub_add_cancel,←mul_smul,←mul_smul] at hz
  have he:(2:ℕ)^(full_cost c (n+1))=(2:ℕ)^(full_cost c n)*(16*2^(4+c^2)):=by
    rw [show full_cost c (n+1)=full_cost c n+(4+(4+c^2)) by
      unfold full_cost;rw [Nat.mul_succ];omega,pow_add,pow_add]
    rfl
  rw [mul_assoc] at hz
  rwa [he]

theorem ordinary_rate [Fact ℓ.Prime] [Fact r.Prime] {τ:GI}
    (sm:Sample p ε m) (h₀:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m ℓ)
    (hχ:Cuts (-(ℓ:ℚ)) χ) (hs:χ τ≠1) (hs':LocalTwo.Splits χ)
    (he:Intertwines i ρ) (hc:Continuous ρ) (hf:F≠F')
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad m)⊆S)
    (hm:Ceiling m χ S r c)
    (hg:cyclo 2 g)
    (ht:T ∘ resGal F=clock t) (ht':IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hu:T ∘ resGal F'=clock u) (hu':IsLocallyConstant u) (hi':∀σ∈inertia,u σ=1)
    (hZ:NormalLog (m:=m) Z) (hh:e+n≤h)
    (hq:quiet (m:cutField χ) (outside ρ r S) T e) (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ U T n e)
    {I:Type} (X:I→Row (m:cutField χ)) (hx:∀l,Settled m ρ r S T F F' h n e (X l)) :
    ∃φ:I→Fin (2^(e*n)),∀j l,φ j=φ l→
      (2:ℕ)^(full_cost c n) • (X j-X l)∈Walls (m:cutField χ) T n e:=by
  induction n generalizing X with
  | zero=>
    refine ⟨fun _=>0,fun j l _=>?_⟩
    rw [zero_rate (X j) (hx j).hold,zero_rate (X l) (hx l).hold,sub_zero,smul_zero]
    exact AddSubgroup.zero_mem _
  | succ n ih=>
    obtain ⟨φ,hφ⟩:=last_labels sm h₀ hχ hs hs' he hc hf hS hB hm
      (fun l σ=>X l σ n) (fun l=>(hx l).hold.top) (fun l=>(hx l).hold.ready.loc n)
      (fun l σ=>((hx l).hold.ready.support σ trivial).kill _)
      (fun l σ hσ=>by rw [(hx l).hold.clean σ hσ];rfl)
      (fun l=>Native.head (hx l).left) (fun l=>Native.head (hx l).right)
    obtain ⟨f,hf₀,hf₁⟩:=collapse φ
    let b:ℕ:=(2:ℕ)^(4+c^2)
    let W:=fun j=>b • (X j-X (f j))
    have hr (j:I): ∃Y:Row (m:cutField χ),Y∈Walls (m:cutField χ) T (n+1) e ∧
        Settled m ρ r S T F F' h n e ((16:ℕ) • (W j-Y)):=by
      obtain ⟨P,hp,hP⟩:=hφ j (f j) (hf₀ j)
      exact Settled.reduce sm hg ht ht' hi hu hu' hi' hZ hh
        (((hx j).sub (hx (f j))).scale b) hq hd hp hP
    choose Y hY hy using hr
    obtain ⟨ξ,hξ⟩:=ih (by omega) (dual_shrink hd (Nat.le_succ _))
      (fun j=>(16:ℕ) • (W j-Y j)) hy
    refine ⟨combine φ ξ (by rw [Nat.mul_succ,add_comm]),fun j l hj=>?_⟩
    obtain ⟨h₁,h₂⟩:=split_eq φ ξ (by rw [Nat.mul_succ,add_comm]) hj
    have hz:=Walls_mono _ T (Nat.le_succ n) e (hξ j l h₂)
    rw [←smul_sub,sub_sub_sub_comm] at hz
    unfold W at hz
    rw [hf₁ _ _ h₁,←smul_sub,sub_sub_sub_cancel_right] at hz
    exact chain_cost _ _ _ hz ((Walls _ _ _ _).sub_mem (hY j) (hY l))

end ReciprocalSums.DescentCohomology.Bank
end
