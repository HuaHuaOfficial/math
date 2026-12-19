import ReciprocalSums.WeilPairing.Unwind

/-! Whole-strip local coboundary, with loss one in the dyadic valuation,
independent of e, n and d, on the same moving prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.DescentCohomology.Tame Clock Descent Filter Finset
open scoped Classical Topology
variable {r d n e:ℕ} [hr:Fact r.Prime]
variable {K:Type} [Field K] [CharZero K] {m:K} {b:Γ K→Circle d} {t s:Γ K→ℕ}
variable {m:ℚ_[r]} {b:Γ ℚ_[r]→Circle d} {t s:Γ ℚ_[r]→ℕ}
    {C D:Circle d→Row m}

theorem single_price (hm:m≠0) (hl:m≠1) (hb:Sweep ⊤ b) (hs:Dual ⊤ t s n e)
    (hd:Active ⊤ b s n e D) (ho:r≠2)
    (hmod:r≡1 [MOD 2^(2*e+n+d+3)]) (g:Γ ℚ_[r])
    (hp:b (g*g)=2^d) (hu:s (g*g)=0) :
    ∃x:Circle d→ℕ→Geom m,(∀j,Fit n e (x j)) ∧
      ∀j,∀f:Γ ℚ_[r],skew m s n f (x (j+b f))-x j=(2:ℕ) • D j f:=by
  have hq:r≡1 [MOD 2^((e+1)+(e+1))]:=Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) hmod
  have hp':r≡1 [MOD 2^((e+n+d+1)+e)]:=Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) hmod
  let U:=unwind hm hl g e
  let x:Circle d→ℕ→Geom m:=fun j i=> -U (D j (g*g) i)
  have hx (j:Circle d) :Fit n e (x j):=by
    have h:=hd.support j (g*g) trivial
    refine ⟨fun i hi=>?_,fun i=>?_⟩
    · change -U (D j (g*g) i)=0
      rw [h.tail _ hi,map_zero,neg_zero]
    change (2:ℕ)^e • -U (D j (g*g) i)=0
    rw [smul_neg,←map_nsmul,h.kill,map_zero,neg_zero]
  refine ⟨x,hx,?_⟩
  intro j f
  have he:=row_commuting hm hl hb hs hd (a:=e+n+d+1) (by omega) (by omega)
    ho hp' (g*g) f j
  rw [hd.law j (g*g) trivial f trivial,hd.law j f trivial (g*g) trivial,hp,hd.anti j f trivial,
    map_neg,skew_turn n s (g*g),hu,turn_zero ((hd.support j f trivial).twist _)] at he
  funext i
  have he':D j (g*g) i-skew m s n f (D (j+b f) (g*g)) i=
      act m (g*g) (D j f i)+D j f i:=by
    have H:=congrFun he i
    change -act m (g*g) (D j f i)+D j (g*g) i=
      skew m s n f (D (j+b f) (g*g)) i+D j f i at H
    calc
      _=act m (g*g) (D j f i)+(-act m (g*g) (D j f i)+D j (g*g) i)-
        skew m s n f (D (j+b f) (g*g)) i:=by abel
      _=_:=by rw [H];abel
  have hw:=congrArg (unwind hm hl g e) he'
  rw [map_sub,unwind_twice hm hl g ((hd.support j f trivial).kill i),
    unwind_skew hm hl g ho hq s f (hd.support _ _ trivial)] at hw
  change (skew m s n f (-(fun l=>U (D (j+b f) (g*g) l))) i) - -U (D j (g*g) i)=
      (2:ℕ) • D j f i
  rw [map_neg,Pi.neg_apply,neg_sub_neg]
  exact hw

theorem single_split (hm:m≠0) (hl:m≠1) (hb:Sweep ⊤ b) (hs:Dual ⊤ t s n e)
    (hc:Active ⊤ b t n e C) (hd:Active ⊤ b s n e D) (ho:r≠2)
    (hmod:r≡1 [MOD 2^(2*e+n+d+3)]) (g:Γ ℚ_[r])
    (hp:b (g*g)=2^d) (hu:s (g*g)=0) {a:ℕ} (ha:1≤a) :
    Split ⊤ (2^e) (joint hm hl b s n e C (((2:ℕ)^a) • D)):=by
  obtain ⟨x,hx,h⟩:=single_price hm hl hb hs hd ho hmod g hp hu
  apply joint_right hm hl hb hs hc (y:=fun j=>(2:ℕ)^(a-1) • x j)
    (fun j=>(hx j).scale _)
  intro j f _
  change ((2:ℕ)^a) • D j f=_
  rw [map_nsmul,←smul_sub,h j f,←mul_smul,←pow_succ,Nat.sub_add_cancel ha]

end ReciprocalSums.WeilPairing.Moving
end

/-! Single-price splitting on the actual moving prime for every
conjugate place. This is not only a split of its U=0 specialization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.Bank Filter Descent Clock
open scoped Classical Topology
variable {p d h n e r:ℕ} [hr:Fact r.Prime] {χ:Quad ℚ} {m:ℚ} {S:Finset ℕ}
  {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Digit h}
  {t s:Γ ℚ→ℕ} {C D:Circle d→Row m}

theorem moving_strip (hm:m≠0) (hl:m≠1) (hχ:Cuts (-(p:ℚ)) χ)
    (hθ:Visible (cutGroup χ) S θ) {g w:cutGroup χ} (hg:AbsoluteFrob r g.val)
    (hv:shave 3 (θ g)=Multiplicative.ofAdd 4)
    (hw:AtInertia r w.val) (hψ:Signed r w ψ)
    (hd:3≤d) (h₂:2<r) (hp:p<r) (hmod:r≡1 [MOD 2^(2*e+n+d+3)])
    (hs:Dual (cutGroup χ) t s n e) (hz:∀u:cutGroup χ,ψ u=1→s u.val=0)
    (hc:Active (cutGroup χ) (phase θ d) t n e C)
    (hy:Active (cutGroup χ) (phase θ d) s n e D) (a:Γ ℚ) {k:ℕ} (hk:1≤k) :
    Split ((cutGroup χ).comap (twistedRes (vertex r) a).toMonoidHom) (2^e)
      (joint (place_ne_zero (vertex r) hm) (place_ne_one (vertex r) hl)
        (phase θ d ∘ twistedRes (vertex r) a) (s ∘ twistedRes (vertex r) a) n e
          (fun j=>pass (vertex r) a (C j)) (fun j=>pass (vertex r) a (((2:ℕ)^k) • D j))):=by
  have hb:=phase_rule (cut_open χ) θ hθ.1 d
  have hba:=hb.at_place (vertex r) a
  have hsa:=hs.at_place (vertex r) a
  have hca:=hc.at_place (vertex r) a
  have hya:=hy.at_place (vertex r) a
  have hall:(cutGroup χ).comap (twistedRes (vertex r) a).toMonoidHom=⊤:=
    branch_all hχ g hg h₂ hp a
  rw [hall] at hba hsa hca hya ⊢
  have ho:¬r∣2:=fun h=>not_le.mpr h₂ (Nat.le_of_dvd (by decide) h)
  obtain ⟨f,u,hu,ht,he⟩:=half_odd ho a hθ hg hv hw hψ hd
  have hzero:s (atVertex r a (f*f))=0:=by
    rw [map_mul,hu]
    exact hz (u*u) (by rw [map_mul,he,one_mul])
  have heq:(fun j=>pass (vertex r) a (((2:ℕ)^k) • D j))=
      ((2:ℕ)^k) • (fun j=>pass (vertex r) a (D j)):=funext fun j=>pass_scale _ _ _ _
  rw [heq]
  exact single_split _ _ hba hsa hca hya (Ne.symm h₂.ne) hmod f ht hzero hk

end ReciprocalSums.WeilPairing.Moving
end
