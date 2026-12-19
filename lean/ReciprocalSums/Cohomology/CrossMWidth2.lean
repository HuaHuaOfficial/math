import ReciprocalSums.Cohomology.CrossMRise
import ReciprocalSums.PrincipalSeries.Width
open ReciprocalSums.DescentCohomology.Shore (SoleFibre PrincipalClock dyadic_linear readAt representation_depth)

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "K" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {I J R D:Type} [Fintype J] [Fintype D] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m₀ m₁:ℚ} {U:Axes (Geom m₀ m₁)}
    {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
    {g:I→cutGroup χ→R→+Geom m₀ m₁} {N:Set (I→cutGroup χ)} {f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O}


variable {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ} {F:cutField χ→+*ℚ_[2]}

theorem Tracks.band (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x))
    (B:Module.Basis J O R) (loc:G₂→cutGroup χ)
    (hloc:∀σ,A.pull (loc σ).val=resGal F σ)
    {n:ℕ} {z:R} (hp:∀ᶠ i in (u:Filter I),Triad.Braid.PricedAt (m₀:=m₀) (m₁:=m₁) n (a i) z loc (L i) (g i))
    (hα:m₀≠0) (hm:m₁≠0) (h₁:m₀≠m₁)
    (h:I→cutGroup χ) (hy:h*h∈strictSet A u F) (hh:lam0 (h*h) = -1)
    (b:R)
    (hb:∀x t,orientAt U u (h*h) (register U u a g) (x,b*t)=0)
    (d:D→World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) (hi:LinearIndependent K (fun i=>rational (d i)))
    (hd:∀i,d i∈envelope U u lam0 (strictSet A u F)) (hD:∀i,d i∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ R u)
    (hbd:∀i x t,d i (x,b*t)=0) :
    ∃q:D ⊕ Fin (imageRank z) → World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O,
      LinearIndependent K (fun i=>rational (q i)) ∧
      (∀i,q i∈envelope U u lam0 {h*h}) ∧ (∀i,q i∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ R u) ∧
      (∀i x t,q i (x,b*t)=0) := by
  have hf := orientAt_inside (tr.inside (U:=U) ha hl) (h*h) hh
  have hs := orientAt_staged (U:=U) (tr.staged (U:=U)) (h*h)
  have he (i:D) : d i∈envelope U u lam0 {h*h} := by
    refine ⟨(hd i).1,(hd i).2.1,?_⟩
    exact fun x hx => (hd i).2.2 x ((Set.singleton_subset_iff.mpr hy) hx)
  have ht (c:R) (hc:translates hf c ∈ envelope U u lam0 (strictSet A u F)) : c*z=0 :=
    tr.balance (U:=U) ha hl B loc hloc hp hα hm h₁ h hh c hc.2.2
  obtain ⟨q,hq,hq',hs',hd',hc'⟩:=saturated B hf hs _ ht d hi hd he hD
  refine ⟨q,hq,hq',hs',?_⟩
  rintro (i|j) x t
  · rw [hd']
    exact hbd i x t
  obtain ⟨c,hc⟩:=hc' j
  rw [hc]
  change orientAt U u (h*h) (register U u a g) (x,c*(b*t))=0
  rw [mul_left_comm c b]
  exact hb x _

section Rank
variable {k:Type} [Field k] [Algebra O k] {q:R →ₐ[O] k}

theorem measured_ker {w:R} {d j:ℕ} (hw:PrincipalClock q w d)
    (hQ:SoleFibre q) (hf:f ∈ envelope U u lam0 N)
    (hl:translates hf (w^(j+1))=0) (hn:translates hf (w^j)≠0) (a:R) :
    translates hf a = 0 ↔ w^(j+1)∣a := by
  constructor
  · intro he
    rcases representation_depth hw a with rfl | ⟨i,b,hb,rfl⟩
    · exact dvd_zero _
    by_cases hi:j < i
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (not_lt.mp hi)
    obtain ⟨v,c,hc,hv⟩:=hQ b hb
    exfalso
    apply hn
    funext ⟨x,t⟩
    have h₁:=congrFun he (x,v*(w^l*t))
    change f (x,w^i*b*(v*(w^l*t)))=0 at h₁
    rw [show w^i*b*(v*(w^l*t))=b*v*(w^(i+l)*t) by rw [pow_add];ring,
        hv,←Algebra.smul_def,row_scale hf] at h₁
    exact (smul_eq_zero.mp h₁).resolve_left hc
  · rintro ⟨z,rfl⟩
    funext ⟨x,t⟩
    change f (x,w^(j+1)*z*t)=0
    rw [mul_assoc]
    exact congrFun hl (x,z*t)

theorem width_of_ker {W:Type} [CommRing W] [Algebra O W]
    (P:R→+*W) (hs:Function.Surjective P)
    (hB:Module.Basis J O W)
    (hf:f ∈ envelope U u lam0 N)
    (h:∀a:R,translates hf a=0 ↔ P a=0) :
    Module.finrank O (LinearMap.range (translates hf)) = Fintype.card J := by
  let T : R →ₗ[O] W := {P.toAddMonoidHom with
    map_smul' := by
      intro c t
      change P (c • t) = c • P t
      apply hB.repr.injective
      apply Finsupp.ext
      intro j
      let l : R→+O:=(hB.coord j).toAddMonoidHom.comp P.toAddMonoidHom
      change l (c • t) = hB.coord j (c • P t)
      rw [dyadic_linear,map_smul]
      rfl }
  have hker:LinearMap.ker (translates hf)=LinearMap.ker T:=by
    ext a
    exact h a
  rw [←(translates hf).quotKerEquivRange.finrank_eq,hker,
    (T.quotKerEquivOfSurjective hs).finrank_eq,Module.finrank_eq_card_basis hB]


end Rank
section
variable {n k r:ℕ} {π:ArithmeticFiber n} (Q:Lens π)
    {s v:I→Γ (cutField χ)→ℕ}

theorem fall_symbol (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (hr:r≤k)
    (BH:Module.Basis J O (Q.space k))
    {J':Type} [Fintype J'] (BL:Module.Basis J' O (Q.space r)) (x:I→cutGroup χ) :
    Q.fall hr (symbol A BH u s v x) = symbol A BL u s v x := by
  unfold symbol
  apply Near.unique BL ((near_anchor BH u _).hom (Q.fall hr))
  refine (near_anchor BL u _).congr ?_
  intro e
  refine Eventually.of_forall fun j=>?_
  have he : Q.fall hr (ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) (s j) (v j) (A.pull (x j).val)) =
      ReciprocalSums.DescentCohomology.Radial.phase (Q.raised r) (s j) (v j) (A.pull (x j).val) := by
    unfold ReciprocalSums.DescentCohomology.Radial.phase
    rw [map_mul,map_pow,map_add,map_one]
    rfl
  rw [he,sub_self]
  exact dvd_zero _

theorem add_width (r k ν D z d:ℕ) (hr:r≤k)
    (hh:k*D≤ν*D+z) (hd:ν*D+(k-r)*D<d) :
    (2*k-r)*D<d+z := by
  have h:2*k-r=k+(k-r):=by omega
  rw [h,Nat.add_mul]
  omega

open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal
variable {Y:I→cutGroup χ→Q.space k→+Geom m₀ m₁}

theorem priced_band
    (hr:r≤k)
    (tr:Tracks u a (fun j x=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) (s j) (v j) (A.pull x.val)) Y)
    (ha:Tendsto a (u:Filter I) atTop)
    (BH:Module.Basis J O (Q.space k))
    {J':Type} [Fintype J'] (BL:Module.Basis J' O (Q.space r))
    (loc:G₂→cutGroup χ) (hloc:∀σ,A.pull (loc σ).val=resGal F σ)
    {z:Q.space k} (hp:∀ᶠ i in (u:Filter I),Triad.Braid.PricedAt (m₀:=m₀) (m₁:=m₁) (n+1) (a i) z loc
      (fun x:cutGroup χ=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) (s i) (v i) (A.pull x.val)) (Y i))
    (hα:m₀≠0) (hm:m₁≠0) (h₁:m₀≠m₁)
    (h:I→cutGroup χ) (hy:h*h∈strictSet A u F) (hh:symbol A BH u s v (h*h)= -1)
    (hb:∀x t,orientAt U u (h*h) (register U u a Y)
      (x,AdjoinRoot.mk (Q.raised k) Q.test^r*t)=0)
    (d:D→World χ I (Q.space r)→ReciprocalSums.EllipticCurves.Evaluation.V O) (hi:LinearIndependent K (fun i=>rational (d i)))
    (hd:∀i,d i∈envelope U u (symbol A BL u s v) (strictSet A u F))
    (hD:∀i,d i∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ (Q.space r) u) :
    ∃q:D ⊕ Fin (imageRank z) → World χ I (Q.space k)→ReciprocalSums.EllipticCurves.Evaluation.V O,
      LinearIndependent K (fun i=>rational (q i)) ∧
      (∀i,q i∈envelope U u (symbol A BH u s v) {h*h}) ∧ (∀i,q i∈ReciprocalSums.CrossPrime.Triad.Shore.staged χ (Q.space k) u) ∧
      (∀i x t,q i (x,AdjoinRoot.mk (Q.raised k) Q.test^r*t)=0) := by
  obtain ⟨hI,hE,hS⟩:= inflate (Q.fall hr) (Q.fall_surj hr)
    (fall_symbol (s:=s) (v:=v) (u:=u) Q A hr BH BL) d hi hd hD
  refine tr.band ha (fun x=>near_anchor BH u _) BH loc hloc hp hα hm h₁ h hy hh _
    hb (fun i=>inflateRow (Q.fall hr) (d i)) hI hE hS ?_
  intro i x t
  change d i (x,Q.fall hr (AdjoinRoot.mk (Q.raised k) Q.test^r*t))=0
  rw [(Q.fall_ker hr _).mpr (dvd_mul_right _ _)]
  have h0:=(hd i).1 x 0 0
  rw [add_zero] at h0
  exact add_left_cancel (h0.symm.trans (add_zero _).symm)


end
end ReciprocalSums.CrossPrime.Triad.Shore
end
