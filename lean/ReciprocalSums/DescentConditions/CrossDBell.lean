import ReciprocalSums.DescentConditions.CrossDTone
import ReciprocalSums.PrimeSelection.CrossPHere
import ReciprocalSums.GaloisActions.CrossGGeometry
import ReciprocalSums.DescentConditions.CrossDQuote
import ReciprocalSums.DescentCohomology.CTBell

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossPrime.Triad.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver CM.AxisPair
open ReciprocalSums.Selmer (Γ Ω ι Quad)
open ReciprocalSums.CrossPrime.Triad.Artin (act)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.Clock
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index dial inverse_address local_axis axis_at)
open ReciprocalSums.CrossDyad.Node
open Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {h r e n:ℕ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F:cutField χ→+*k} {b₀:GI} {g:Γ k}
    {ψ:(cutField χ).fixingSubgroup→*Digit h} {s:(cutField χ).fixingSubgroup}
    {ξ:cutGroup χ→*Digit h}

theorem outside_tone (sm:RadicalFrame α β) (he:Intertwines i ρ)
    (hb:divisors (Geometry.bad α β)⊆S) (hs:Signed r s ψ)
    (d:Index h→Geom (α:cutField χ) (β:cutField χ))
    (hd:∀σ j,act (α:cutField χ) (β:cutField χ) σ (((2:ℕ)^e • d) j)=
       ((2:ℕ)^e • d) (j+(inverse_address ρ ψ σ).toAdd))
    (n:ℕ) (σ:Γ (cutField χ)) (hσ:σ∈outside ρ r S) :
    paint (α:cutField χ) (β:cutField χ) (dial (inverse_address ρ ψ)) h n d σ=0:=by
  obtain ⟨Q,hQ,hv,hg⟩:=hσ.1
  have ht:ψ (ρ σ)=1:=hs.2.2.1 _ ⟨Q,hQ,fun w=>hv (Q.mul_mem_left _ w),hg⟩
  have ha:dial (inverse_address ρ ψ) σ=0:=by
    change ((ψ (ρ σ))⁻¹).toAdd.val=0
    rw [ht,inv_one]
    exact ZMod.val_zero
  have hz:charge (α:cutField χ) (β:cutField χ) (dial (inverse_address ρ ψ)) h σ d=0:=by
    funext j
    have hv:=dial_kill hd σ j
    change (2:ℕ)^e • (act (α:cutField χ) (β:cutField χ) σ (d (j-dial (inverse_address ρ ψ) σ))-d j)=0 at hv
    change act (α:cutField χ) (β:cutField χ) σ (d (j-dial (inverse_address ρ ψ) σ))-d j=0
    rw [ha,Nat.cast_zero,sub_zero] at hv ⊢
    obtain ⟨P,hP⟩:=(here_exact i α β).surjective (d j)
    rw [←hP,←here_act he,←map_sub] at hv ⊢
    have hd':(2:ℕ)^e • (act α β (ρ σ).val P-P)=0:=
      (here_exact i α β).injective (by rw [map_nsmul,hv,map_zero])
    have hz':act α β (ρ σ).val P-P=0:=Geometry.off_difference sm hb hσ P hd'
    rw [hz',map_zero]
  change ReciprocalSums.DescentCohomology.Bank.FiniteRow.read n (charge (α:cutField χ) (β:cutField χ) (dial (inverse_address ρ ψ)) h σ d)=0
  rw [hz,map_zero]


variable {V:Index h→Geom α β}

def tuned (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (a:Index h)
    (V:Index h→Geom α β) : Index h→Geom (α:cutField χ) (β:cutField χ):=
  here i α β ∘ Solving.charge (billTable (β/α) a) (fun j=>V (-j))

theorem tuned_shift (he:Intertwines i ρ)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀w:cutGroup χ,∀j,act α β w.val (V j)=V (j+(ξ w).toAdd))
    (a:Index h) (σ:Γ (cutField χ)) (j:Index h) :
    act (α:cutField χ) (β:cutField χ) σ (tuned i a V j)=tuned i a V (j+(inverse_address ρ ψ σ).toAdd):=by
  let w:cutGroup χ:=⟨(ρ σ).val,by rw [←cut_fixing];exact (ρ σ).property⟩
  have hx:ψ (ρ σ)=ξ w:=hv _ _ rfl
  unfold tuned
  rw [Function.comp_apply,←here_act he]
  change here i α β (G5.CTSk.actHom (stable α β) w.val (Solving.charge (billTable (β/α) a) (fun j=>V (-j)) j))=
    here i α β (Solving.charge (billTable (β/α) a) (fun j=>V (-j)) (j+(-(ψ (ρ σ)).toAdd)))
  rw [hx,Solving.charge_map]
  congr 1
  unfold Solving.charge
  apply Finset.sum_congr rfl
  intro l _
  change billTable (β/α) a l • act α β w.val (V (-(j-l)))=billTable (β/α) a l • V (-(j+(-(ξ w).toAdd)-l))
  rw [hV,show -(j+(-(ξ w).toAdd)-l)=-(j-l)+(ξ w).toAdd by abel]

theorem tuned_at (pk:Packet α β) (he:Intertwines i ρ) (ha:Aligned i F b₀)
    (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀w:cutGroup χ,∀j,act α β w.val (V j)=V (j+(ξ w).toAdd)) (g:Γ k) :
    place pk F ∘ tuned i (-(local_axis ρ ψ F g).toAdd) V=
      markP (m:=β/α) g ∘ (fun j=>Disk.back β pk.disk b₀ (V (-j))):=by
  let w:cutGroup χ:=⟨_,cut_send hχ b₀ g⟩
  have hv' : (local_axis ρ ψ F g).toAdd=(ξ w).toAdd := by
    rw [axis_at he ha hχ hv]
    rfl
  funext j
  simp only [tuned,Function.comp_apply,aligned_point pk ha]
  rw [Solving.charge_map]
  change (∑i:Index h,billTable (β/α) (-(local_axis ρ ψ F g).toAdd) i •
    (Disk.back β pk.disk b₀ ∘ (fun l=>V (-l))) (j-i))=_
  rw [bill_apply,markP,strike,Disk.back_act,hv']
  simp only [Function.comp_apply,neg_add,neg_neg]
  have hh : G5.CTSk.act (stable α β) (send b₀ g) (V (-j)) = V (-j+(ξ w).toAdd) := hV w _
  rw [hh]

theorem tuned_killed {a v:ℕ} (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (d:Index h) (hx:a • ((2:ℕ)^v • ∑j,V j)=0) :
    a • ((2:ℕ)^v • ∑j,tuned i d V j)=0:=by
  have hn:(∑j:Index h,V (-j))=∑j,V j:=Equiv.sum_comp (Equiv.neg (Index h)) V
  simp only [tuned,Function.comp_apply]
  rw [←map_sum,Solving.charge_total,hn,←map_nsmul,←map_nsmul,
    smul_comm ((2:ℕ)^v) (∑j,billTable (β/α) d j),smul_comm a (∑j,billTable (β/α) d j),hx,smul_zero,map_zero]

theorem tuned_total (he:Intertwines i ρ)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀w:cutGroup χ,∀j,act α β w.val (V j)=V (j+(ξ w).toAdd))
    (a:Index h) (σ:Γ (cutField χ)) :
    act (α:cutField χ) (β:cutField χ) σ (∑j,tuned i a V j)=∑j,tuned i a V j:=by
  change G5.CTSk.actHom (stable (α:cutField χ) (β:cutField χ)) σ (∑j,tuned i a V j)=_
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun j _=>tuned_shift he hv hV a σ j)).trans
    (Equiv.sum_comp (Equiv.addRight (inverse_address ρ ψ σ).toAdd) (tuned i a V))

theorem lifted (sm:RadicalFrame α β) (e:ℕ) (Y:Index h→Geom (α:cutField χ) (β:cutField χ)) :
    ∃d:Index h→Geom (α:cutField χ) (β:cutField χ), (2:ℕ)^e • d=Y:=by
  have h₁:(α:cutField χ)≠0:=by exact_mod_cast (sm.pos.trans sm.lt).ne'
  have h₂:(β:cutField χ)≠0:=by exact_mod_cast sm.pos.ne'
  have h₃:(α:cutField χ)≠(β:cutField χ):=by exact_mod_cast sm.lt.ne'
  let f:∀X:Geom (α:cutField χ) (β:cutField χ), ∃Y,Y+Y=X :=
    Triad.halve (α:=ι (cutField χ) (α:cutField χ)) (β:=ι (cutField χ) (β:cutField χ))
      (fun hz=>h₁ ((ι (cutField χ)).injective (hz.trans (map_zero _).symm)))
      (fun hz=>h₂ ((ι (cutField χ)).injective (hz.trans (map_zero _).symm)))
      (fun hz=>h₃ ((ι (cutField χ)).injective hz))
  exact ⟨fun j=>Integral.halves f (Y j) e,funext fun j=>Integral.many f (Y j) e⟩

theorem lifted_at (pk:Packet α β) {d:Index h→Geom (α:cutField χ) (β:cutField χ)} (he:Intertwines i ρ)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀w:cutGroup χ,∀j,act α β w.val (V j)=V (j+(ξ w).toAdd))
    {a:Index h} (hd:(2:ℕ)^e • d=tuned i a V) (F:cutField χ→+*k) :
    Shift ((local_axis ρ ψ F)⁻¹) ((2:ℕ)^e • (place pk F ∘ d)):=by
  intro σ j
  simp only [Pi.smul_apply,Function.comp_apply,←map_nsmul,←place_act]
  have hd':∀j,(2:ℕ)^e • d j=tuned i a V j:=fun j=>congrFun hd j
  rw [hd',hd',tuned_shift he hv hV]
  rfl

end ReciprocalSums.CrossPrime.Triad.Bank.FiniteRow
end
