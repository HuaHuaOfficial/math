import ReciprocalSums.ModularForms.CrossHResidual

/-! Simultaneous diagonal correction using honest geometric
division by two. The sections need only preserve zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Repair
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.CrossPrime.Triad.Artin ReciprocalSums.CrossPrime.Triad.Relative
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
variable {w i k:ℕ}
theorem active_delta {f:Γ K→Artin.Slot m D a b n} (hf:∀g,Veiled d (f g))
    {u:Γ K→Beam m D w} (hi:Active a b d i)
    (hu:∀g j,(u g).val 0 j=(2:ℕ)^depth a b (d+1) i • (f g).val i j)
    (hw:w≤n) (ht:a+(b+1)≤h) (hn:a+(n+1)≤h) (hm:1+(w+1)≤h) (g t:Γ K) (j:ℕ) :
    (delta (micro m D ξ ζ hm) u g t).val 0 j=
      (2:ℕ)^depth a b (d+1) i • (delta (orbit ξ ζ ht hn) f g t).val i j := by
  change (u g).val 0 j+(micro m D ξ ζ hm g (u t)).val 0 j-(u (g*t)).val 0 j=
    _ • ((f g).val i j+(orbit ξ ζ ht hn g (f t)).val i j-(f (g*t)).val i j)
  rw [hu,hu,active_move hi (hf t) (hu t) hw ht hn hm g j,smul_sub,smul_add]

section
variable [CharZero K] (hm:m≠0) (hl:m≠D) (hd:D≠0)
include hm hl hd

theorem numerator (k:ℕ) (x:Geom m D) : ∃y:Geom m D,(2:ℕ)^k • y=x := by
  induction k generalizing x with
  | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
  | succ k ih =>
    obtain ⟨t,ht⟩:=halve (ReciprocalSums.Selmer.emb_zero hm) (ReciprocalSums.Selmer.emb_zero hd) ((ι K).injective.ne hl) x
    obtain ⟨y,hy⟩:=ih t
    exact ⟨y,by rw [pow_succ',mul_smul,hy,two_smul,ht]⟩

theorem division : ∃P:ℕ→Geom m D→Geom m D,(∀k,P k 0=0) ∧
    ∀k x,(2:ℕ)^k • P k x=x := by
  choose p hp using numerator hm hl hd
  exact ⟨fun k x=>if x=0 then 0 else p k x,fun _=>ite_eq_left rfl,fun k x=>by
    dsimp only
    split
    next h=>exact (smul_zero _).trans h.symm
    exact hp k x⟩

theorem raise_rows (a b d n:ℕ) (hw:w≤n) (u:ℕ→Γ K→Beam m D w)
    (hu:∀i,ReciprocalSums.DescentCohomology.Block.One R (u i)) :
    ∃f:Γ K→Artin.Slot m D a b n,
      ReciprocalSums.DescentCohomology.Block.One R f ∧ (∀g,Shallow w (f g)) ∧ (∀g,Veiled d (f g)) ∧
      ∀i,Active a b d i → i≤b → ∀g j,(u i g).val 0 j=
        (2:ℕ)^depth a b (d+1) i • (f g).val i j := by
  obtain ⟨p,h0,hp⟩:=division hm hl hd
  let y:Γ K→Board m D:=fun g i j=>if Active a b d i ∧ i≤b then
    p (depth a b (d+1) i) ((u i g).val 0 j) else 0
  have hv (g:Γ K) (i j:ℕ) : (2:ℕ)^depth a b d i • y g i j=0:=by
    unfold y
    split
    next hi=>
      rw [active_loss hi.1,pow_succ',mul_smul,hp]
      exact (u i g).property.1 0 j
    exact smul_zero _
  have hw' (g:Γ K) (i j:ℕ) (e:w<j) : y g i j=0:=by
    unfold y
    split
    · rw [(u i g).property.2 _ _ (Or.inr e),h0]
    rfl
  let f:Γ K→Artin.Slot m D a b n:=fun g=>⟨y g,fun i j=>pow_raise
    (show depth a b d i≤a from Nat.sub_le _ _) (hv g i j),by
      intro i j e
      rcases e with hi|hj
      · exact ite_eq_right (by omega:¬(Active a b d i ∧ i≤b))
      exact hw' g i j (by omega)⟩
  refine ⟨f,⟨?_,?_,?_⟩,hw',hv,?_⟩
  · apply ReciprocalSums.CrossPrime.Triad.Relative.near
    intro i j s
    filter_upwards [(hu i).near s] with t ht
    change y t i j=y s i j
    unfold y
    rw [ht]
  · intro g hg
    apply Subtype.ext
    funext i j
    change y g i j=0
    unfold y
    rw [(hu i).strict _ hg]
    split
    · exact h0 _
    rfl
  · intro g hg t
    constructor
    · apply Subtype.ext
      funext i j
      change y (g*t) i j=y t i j
      unfold y
      rw [((hu i).coset _ hg t).1]
    apply Subtype.ext
    funext i j
    change y (t*g) i j=y t i j
    unfold y
    rw [((hu i).coset _ hg t).2]
  intro i hi hb g j
  change _=_ • y g i j
  rw [show y g i j=p (depth a b (d+1) i) ((u i g).val 0 j) from ite_eq_left ⟨hi,hb⟩,hp]

end
end ReciprocalSums.CrossPrime.Triad.Repair
end
