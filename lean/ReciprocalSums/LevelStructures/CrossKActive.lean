import ReciprocalSums.CMForms.CMActualCube
import ReciprocalSums.GaloisActions.CrossGCount

/-! One active inert place for a three-root curve, simultaneously preserving the
two denominators, the original residue field, the signed cut and the primitive
inertia generator. No independent reduction hypotheses enter the budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.Frobenius (GI AA ZI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (PairClass Form Oriented DyadicAt point)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (liftJ)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
  (Pool Transit Primitive ladder Contains Initial Tracks Well code code_add code_empty)
open ReciprocalSums.EllipticCurves.Derivative (Distribution)
open ReciprocalSums.EllipticCurves.Derivative.Distribution (Quiet)
open ReciprocalSums.EllipticCurves.TameLine (inertiaOver Universal choose_universal)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {α β:ℚ} {χ:Quad ℚ}
  {B B' a b:ℕ} {γ τ:Γ ℚ} {U:Axes (Geom α β)}
  {y:A} {d:ℤ}

variable {p ℓ:ℕ} {v:ReciprocalSums.EllipticCurves.Derivative.Place χ}

theorem residual_choice (s : RadicalFrame α β)
    (w : Counted U χ τ p a b ℓ γ) (hb : (max α.den β.den)≤b) :
    let _ : Fact ℓ.Prime := ⟨w.prime⟩
    ∃ (k : Type) (_h : Field k) (_ : CharP k ℓ) (_ : IsAlgClosed k),
      ∃ (ρ : ZI →+* k) (f : Geom α β →+ fiber α β ℓ k), Reduction α β ℓ ρ γ f := by
  let : Fact ℓ.Prime := ⟨w.prime⟩
  obtain ⟨k,hk,hℓ,hc,ρ,hρ⟩ := ReciprocalSums.EllipticCurves.Good.choose_place w.frob
  obtain ⟨f,hf⟩ := reduce (s.pos.trans s.lt).ne' s.pos.ne' s.lt.ne'
    ((le_max_left _ _).trans_lt (hb.trans_lt w.fresh))
    ((le_max_right _ _).trans_lt (hb.trans_lt w.fresh)) w.good hρ
  exact ⟨k,hk,hℓ,hc,ρ,f,hf⟩

structure Active (α β:ℚ) (r N B:ℕ) (v:ReciprocalSums.EllipticCurves.Derivative.Place χ) : Prop where
  prime : v.q.Prime
  large : B<v.q
  odd : 2<v.q
  cop : ¬v.q∣N
  inert : ¬IsSquare (-(r:ZMod v.q))
  datum : letI : Fact v.q.Prime := ⟨prime⟩
          ∃ (k:Type) (_:Field k) (_:CharP k v.q) (_:IsAlgClosed k)
            (ρ:ZI→+*k) (f:Geom α β→+fiber α β v.q k) (σ:inertiaOver χ ρ),
            σ.val=v.inertia ∧ Universal v.q (v.q+1) σ ∧ (E (muBar α v.q) (muBar β v.q)).Δ≠0 ∧
              Reduction α β v.q ρ v.frob f

theorem activate (s:RadicalFrame α β) (aux:Counted U χ τ r a b q γ)
    (hp:0<r) (hχ:Cuts (-(r:ℚ)) χ) (hn:¬q∣N) (hm:(max α.den β.den)≤b) :
    ∃ σ:cutGroup χ, Active α β r N b ⟨q,σ,γ⟩ := by
  let _ : Fact q.Prime := ⟨aux.prime⟩
  obtain ⟨k,hk,hc,ha,ρ,f,red⟩ := residual_choice s aux hm
  have hd : ¬q∣q+1 := by
    intro h
    exact aux.prime.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp h)
  obtain ⟨σ,hs⟩ := choose_universal ρ hp aux.odd aux.past hχ (Nat.succ_pos q) hd
  exact ⟨σ.val,aux.prime,aux.fresh,aux.odd,hn,aux.inert,k,hk,hc,ha,ρ,f,σ,rfl,hs,aux.good,red⟩

theorem Active.repair [NeZero N] (hv:Active α β r N B v)
    (h:Transit o π ιc χ n B' H) (hb:B'≤B)
    (hk:0<k) (hp:Pool N v.q k) (hy:Primitive H y (v.q*k)) {g:cutGroup χ}
    (he:g.val (liftJ ιc (point π o (ladder H y k)) 0)=
      liftJ ιc (point π o (ladder H y k)) 0) :
    ∃a:ℕ,a<v.q+1 ∧ ((v.inertia^a)⁻¹*g).val.toRingHom ∘
      liftJ ιc (point π o (ladder H y (v.q*k))) =
      liftJ ιc (point π o (ladder H y (v.q*k))) := by
  let _ : Fact v.q.Prime := ⟨hv.prime⟩
  obtain ⟨k',hk',hc,ha,ρ,f,σ,hσ,hu,_,_⟩ := hv.datum
  rw [←hσ]
  exact h.repair hv.odd (hb.trans_lt hv.large) hv.cop hv.inert hu hk hp hy he


theorem Active.below (h:Active α β r N B v) (hb:B'≤B) : Active α β r N B' v :=
  ⟨h.prime,hb.trans_lt h.large,h.odd,h.cop,h.inert,h.datum⟩


section Finite
variable {I : Type*} [DecidableEq I]
omit [DecidableEq I] in
theorem code_pos {v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ} (h:∀i,Active α β r N B (v i))
    (s:Finset I) : 0<code v s := by
  exact Finset.prod_pos fun i _=>(h i).prime.pos

omit [DecidableEq I] in
theorem code_pool {v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ} (h:∀i,Active α β r N B (v i))
    (hs:Function.Injective (fun i=>(v i).q)) {s:Finset I} {i:I} (hi:i∉s) :
    Pool N (v i).q (code v s) := by
  intro p hp hd
  obtain ⟨j,hj,hd'⟩ := (hp.prime.dvd_finsetProd_iff (fun i=>(v i).q)).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (h j).prime).mp hd'
  subst p
  refine ⟨(h j).odd,(h j).cop,fun hdiv=>hi ?_⟩
  have hij := hs ((Nat.prime_dvd_prime_iff_eq (h i).prime (h j).prime).mp hdiv)
  rwa [hij]


variable [NeZero N]
omit [DecidableEq I] in
theorem probe_budget (s:RadicalFrame α β) (hr:RealBase α β U χ τ)
    (hr₀:0<r) (hχ:Cuts (-(r:ℚ)) χ) (hQ:q.Prime) (hQ₂:2<q) (hQN:¬q∣N)
    (v:I→ReciprocalSums.EllipticCurves.Derivative.Place χ) [Fintype I] (ha:2≤a) :
    ∃ b,∀ {ℓ:ℕ} {g:Γ ℚ},Auxiliary U χ τ r a b ℓ g →
      ∃σ:cutGroup χ,let z : ReciprocalSums.EllipticCurves.Derivative.Place χ := ⟨ℓ,σ,g⟩;
        Active α β r N B z ∧ Pool N ℓ q ∧ (∀i,(v i).q<ℓ) ∧
        ∃c,Counted U χ τ r a c ℓ g := by
  let T := max (max (max B N) (max q (max α.den β.den))) (Finset.univ.sup fun i=>(v i).q)
  obtain ⟨b,hb⟩:=count_bound hr.real s (a-1) T
  refine ⟨b,?_⟩
  intro ℓ g hg
  have h:=@hb U χ r ℓ g
  rw [Nat.sub_add_cancel (show 1≤a by omega)] at h
  have hc:=h hg
  have ht:T<ℓ:=hc.fresh
  have hx:= (max_lt_iff.mp ht).1
  have hn:¬ℓ∣N:=Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (max_lt_iff.mp (max_lt_iff.mp hx).1).2
  have hq:= (max_lt_iff.mp (max_lt_iff.mp hx).2).1
  obtain ⟨σ,hσ⟩:=activate s hc hr₀ hχ hn
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  refine ⟨σ,hσ.below (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),?_,?_,T,hc⟩
  · intro z hzp hzd
    have he: z=q:=(Nat.prime_dvd_prime_iff_eq hzp hQ).mp hzd
    subst z
    exact ⟨hQ₂,hQN,Nat.not_dvd_of_pos_of_lt hQ.pos hq⟩
  · exact fun i=>(Finset.le_sup (f:=fun i=>(v i).q) (Finset.mem_univ i)).trans_lt (max_lt_iff.mp ht).2

end Finite

end ReciprocalSums.CrossPrime.Triad
end
