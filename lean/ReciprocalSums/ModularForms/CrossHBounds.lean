import ReciprocalSums.ModularForms.CrossHFull

/-! Untruncated cardinal lower bound at every actual stage. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.CrossPrime.Triad.Artin ReciprocalSums.CrossPrime.Triad.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped ReciprocalSums.CrossPrime.Triad.Wires
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
open ReciprocalSums.CrossPrime.Triad.Wires (Jet)
open ReciprocalSums.DescentCohomology.Dual (probes)
open ReciprocalSums.DescentCohomology.Scarcity (packed)
open ReciprocalSums.DescentCohomology.Repair (stack_bound)
variable {I:Set (Γ K)} {F:K→+*ℚ_[2]} {ht:a+(b+1)≤h} {hn:a+(n+1)≤h}
  {w z:Γ K→ℕ}

theorem probe_bound (l:Fin d→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D w z I F a b n))
    (hp:Function.Injective (probes T l (b+1))) :
    Finite (Cell m D w z I F a b n) ∧
    Nat.card (Cell m D w z I F a b n)≤(2^a)^(d*(b+1)) := by
  have hu (x:Cell m D w z I F a b n) (v:Fin d × Fin (b+1)) :
      (2:ℕ)^a • probes T l (b+1) x v=0 := by
    change ((2:ℕ)^a • (probes T l (b+1) x)) v=0
    rw [←map_nsmul,killed,map_zero]
    rfl
  choose r hr using fun x v=>packed _ (hu x v)
  have hi:Function.Injective r:=by
    intro x y e
    apply hp
    funext v
    rw [←hr x v,←hr y v,e]
  let : Fintype (Cell m D w z I F a b n):=Fintype.ofInjective r hi
  refine ⟨inferInstance,?_⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    using Fintype.card_le_of_injective _ hi

theorem exact_size [CharZero K] (G:Guard m D ξ ζ R I F ht hn) (hm:m≠0) (hl:m≠D) (hd:D≠0)
    (h8:8≤n) (hw:8*(a+b)≤n+1)
    (hs:∀x:Soc m D (project ξ) (project ζ) I F a b n,∀g∈R.strict,x.val.val g=0)
    (ho:∀x:Soc m D (project ξ) (project ζ) I F a b n,∀g∈R.outside,x.val.val g=0)
    (e:(Fin d→ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern (project ζ)) I F 8)
    (l:Fin d→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D (project ξ) (project ζ) I F a b n))
    (hp:Function.Injective (probes T l (b+1))) :
    Nat.card (Cell m D (project ξ) (project ζ) I F a b n)=(2^a)^(d*(b+1)) := by
  obtain ⟨hfin,hmax⟩:=probe_bound l hp
  let Y:(Fin d→ZMod 2) ≃ Soc m D (project ξ) (project ζ) I F a b n:=
    e.toEquiv.trans (leaf_equiv G.ha h8 G.drop).symm.toEquiv
  choose y hy using fun t=>raise_socle G (Y t) hm hl hd h8 hw (hs _) (ho _)
  have hi:Function.Injective (fun t=>(2:ℕ)^(a-1) • (Artin.T^b) (y t)):=by
    intro t u he
    exact Y.injective (Subtype.ext ((hy t).symm.trans (he.trans (hy u))))
  have hg:=stack_bound Artin.T y a b t_zero killed hi
  have hcard:Nat.card (Fin d→ZMod 2)=2^d:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [hcard,←pow_mul,←pow_mul,mul_left_comm d a (b+1),pow_mul (2:ℕ) a (d*(b+1))] at hg
  exact le_antisymm hmax hg

end ReciprocalSums.CrossPrime.Triad.Repair
end
