import DotsGoodSystem
import DotsGoodHecke

/-! Red81a. Actual integral branches.  For z ↦ d z + i/p the
complete Fourier series first receives the root-of-unity twist, then
its indices are multiplied by d. No truncation and no cancellation
of p in the coefficient ring. -/
set_option autoImplicit false
set_option maxHeartbeats 570000
noncomputable section
namespace DotsCurve.FrobProof.Triples
open Center.Receiver.CM.QSeries.Wheel UpperHalfPlane Filter Function
open scoped Classical
local notation "𝕢" => Periodic.qParam

abbrev IntCoord := analytic (Int.castRingHom ℂ)

variable {S k : Type} [CommRing S] [Field k]
  {e : S →+* ℂ} {π : S →+* k}
  {d : ℕ}

structure Pulling (e : S →+* ℂ) (u : S) (d : ℕ) (f : ℍ → ℍ) : Prop where
  pos : d≠0
  inf : Tendsto f atImInfty atImInfty
  formula : ∀ z : ℍ, 𝕢 1 (f z)=e u*(𝕢 1 z)^d

namespace Pulling
open analytic
variable {u : S} {f : ℍ → ℍ} (h : Pulling e u d f)

def pull (a : IntCoord) : analytic e :=
  ⟨(PowerSeries.expand d h.pos (PowerSeries.rescale u
      (PowerSeries.map (Int.castRingHom S) (formal (Int.castRingHom ℂ) a))),
    fun z => evalZ _ (f z) a),by
    intro z
    have hi : Injective (fun j : ℕ => d*j) := fun _ _ he => mul_left_cancel₀ h.pos he
    refine (hi.hasSum_iff ?_).mp ?_
    · intro j hj
      have hn : ¬d∣j := fun ⟨t,ht⟩ => hj ⟨t,ht.symm⟩
      change PowerSeries.coeff j (PowerSeries.map e
        (PowerSeries.expand d h.pos (PowerSeries.rescale u
          (PowerSeries.map (Int.castRingHom S) (formal (Int.castRingHom ℂ) a))))) * (𝕢 1 z)^j = 0
      rw [PowerSeries.coeff_map,PowerSeries.coeff_expand_of_not_dvd _ _ _ hn,map_zero,zero_mul]
    · change HasSum (fun j : ℕ => PowerSeries.coeff (d*j) (PowerSeries.map e
        (PowerSeries.expand d h.pos (PowerSeries.rescale u
          (PowerSeries.map (Int.castRingHom S) (formal (Int.castRingHom ℂ) a))))) * (𝕢 1 z)^(d*j))
        (evalZ _ (f z) a)
      refine (series_at a (f z)).congr_fun fun j => ?_
      simp only [PowerSeries.coeff_map,PowerSeries.coeff_expand_mul,PowerSeries.coeff_rescale,
        map_mul,map_pow,map_intCast,Int.coe_castRingHom,h.formula,pow_mul,mul_pow]
      ring⟩

theorem coeff (a : IntCoord) (j : ℕ) :
    PowerSeries.coeff (d*j) (reduce e π (h.pull a)) =
      (π u)^j * ((PowerSeries.coeff j (formal (Int.castRingHom ℂ) a) : ℤ) : k) := by
  change PowerSeries.coeff (d*j) (PowerSeries.map π
    (PowerSeries.expand d h.pos (PowerSeries.rescale u
      (PowerSeries.map (Int.castRingHom S) (formal (Int.castRingHom ℂ) a)))))=_
  rw [PowerSeries.coeff_map,PowerSeries.coeff_expand_mul,PowerSeries.coeff_rescale,
    PowerSeries.coeff_map,map_mul,map_pow,Int.coe_castRingHom,map_intCast]

theorem at_center (a : IntCoord) :
    close e π (h.pull a) = ((PowerSeries.constantCoeff (formal (Int.castRingHom ℂ) a) : ℤ) : k) := by
  change PowerSeries.constantCoeff (reduce e π (h.pull a)) = _
  have he := h.coeff (π:=π) a 0
  simpa only [Nat.mul_zero,PowerSeries.coeff_zero_eq_constantCoeff_apply,pow_zero,one_mul] using he

theorem prime (a : IntCoord) (hu : π u=1) :
    reduce e π (h.pull a) = PowerSeries.expand d h.pos
      (PowerSeries.map (Int.castRingHom k) (formal (Int.castRingHom ℂ) a)) := by
  apply PowerSeries.ext
  intro j
  by_cases hj : d∣j
  · obtain ⟨n,rfl⟩ := hj
    rw [h.coeff,hu,one_pow,one_mul,PowerSeries.coeff_expand_mul,PowerSeries.coeff_map]
    rfl
  change PowerSeries.coeff j (PowerSeries.map π
    (PowerSeries.expand d h.pos (PowerSeries.rescale u
      (PowerSeries.map (Int.castRingHom S) (formal (Int.castRingHom ℂ) a)))))=_
  rw [PowerSeries.coeff_map,PowerSeries.coeff_expand_of_not_dvd _ _ _ hj,
    PowerSeries.coeff_expand_of_not_dvd _ _ _ hj,map_zero]

end Pulling

def Chart {c : ℂ} (A : Coord IntCoord) (F : ℍ → Points c) : Prop :=
  (∀ᶠ z : ℍ in atImInfty, Shows (analytic.evalZ _ z ∘ A) (F z)) ∧
  PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 0))=0 ∧
  PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 1))≠0 ∧
  PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 2))=0

variable {K : Type} [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] {c : ℂ} {a : k} {v : K}
    {F : ℍ → Points c} {A : Coord IntCoord}

theorem Chart.realize (h : Chart A F) (D : System e π c a v)
    (hy : ((PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 1)):ℤ):k)≠0)
    {u : S} {f : ℍ → ℍ} (g : Pulling e u d f) :
    ∃ P : Points v, Realizes D.diagram (g.pull ∘ A) (F ∘ f) 0 P := by
  refine specialize D.diagram (A:=g.pull ∘ A) (f:=F ∘ f) (g.inf.eventually h.1) 0 (origin ?_ ?_ ?_)
  · change analytic.close e π (g.pull (A 0))=0
    rw [g.at_center,h.2.1,Int.cast_zero]
  · change analytic.close e π (g.pull (A 1))≠0
    rwa [g.at_center]
  · change analytic.close e π (g.pull (A 2))=0
    rw [g.at_center,h.2.2.2,Int.cast_zero]

def reduced (k : Type) [Field k] (a : IntCoord) (d : ℕ) (hd : d≠0) : PowerSeries k :=
  PowerSeries.expand d hd (PowerSeries.map (Int.castRingHom k) (analytic.formal (Int.castRingHom ℂ) a))

theorem Chart.unit_twist (h : Chart A F) (D : System e π c a v)
    (hy : ((PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 1)):ℤ):k)≠0)
    {u : S} {f : ℍ → ℍ} (g : Pulling e u d f) (gu : π u=1) :
    ∃ P : Points v, Pass D.diagram (F ∘ f) P ∧
      Shows (fun i => algebraMap (PowerSeries k) K (reduced k (A i) d g.pos)) P := by
  obtain ⟨P,hP⟩ := h.realize D hy g
  refine ⟨P,⟨_,hP⟩,?_⟩
  have he : (fun i => algebraMap (PowerSeries k) K (reduced k (A i) d g.pos)) =
      D.diagram.gen ∘ (g.pull ∘ A) :=
    funext fun i => congrArg (algebraMap (PowerSeries k) K) (g.prime (A i) gu).symm
  rw [he]
  exact hP.reduced

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

theorem reduced_frob (k : Type) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (a : IntCoord) (d : ℕ) (hd : d≠0) :
    reduced k a (p*d) (mul_ne_zero hp.out.ne_zero hd)=(reduced k a d hd)^p := by
  have he : (frobenius k p).comp (Int.castRingHom k)=Int.castRingHom k := by
    exact Subsingleton.elim _ _
  rw [←PowerSeries.map_frobenius_expand p hp.out.ne_zero]
  unfold reduced
  rw [PowerSeries.expand_mul p hp.out.ne_zero d hd,PowerSeries.map_expand,PowerSeries.map_expand,
    ←RingHom.comp_apply (PowerSeries.map (frobenius k p)) (PowerSeries.map (Int.castRingHom k)),
    ←PowerSeries.map_comp,he]

end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.Chart.realize
#print axioms DotsCurve.FrobProof.Triples.Chart.unit_twist
#print axioms DotsCurve.FrobProof.Triples.reduced_frob
end

/-! Red81b. Actual Fourier substitutions at a prime.  Each old root of
unity remains in the integral ring. Only a pth root, not a prime-to-p
root, is sent to one by the new residue map. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace DotsCurve.FrobProof.Triples
open Center.Receiver.CM.QSeries.Wheel UpperHalfPlane Filter Function
open Inert DotsMod.Projector TateImage WeierstrassCurve
open scoped Classical
local notation "𝕢" => Periodic.qParam
variable {S k K : Type} [CommRing S] [Field k] [Field K] {e : S →+* ℂ}
    {π : S →+* k} {d p : ℕ} [hp : Fact p.Prime]

def dil (d : ℕ) (hd : d≠0) (z : ℍ) : ℍ := ⟨d*(z:ℂ),by
  simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]; exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd) : (0:ℝ)<d) z.im_pos⟩

lemma dil_formula (e : S →+* ℂ) (hd : d≠0) : Pulling e 1 d (dil d hd) := by
  refine ⟨hd,?_,?_⟩
  · intro s hs
    obtain ⟨t,ht⟩ := (atImInfty_mem _).mp hs
    refine (atImInfty_mem _).mpr ⟨t,fun z hz => ht (dil d hd z) ?_⟩
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    exact hz.trans (by
      change (z:ℂ).im ≤ ((d:ℂ)*(z:ℂ)).im
      simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]; exact le_mul_of_one_le_left z.im_pos.le hd')
  · intro z
    unfold Periodic.qParam
    rw [map_one,one_mul,←Complex.exp_nat_mul]
    rw [show ((dil d hd z):ℂ)=(d:ℂ)*(z:ℂ) from rfl]
    congr 1
    ring

def Roots (e : S →+* ℂ) : Prop :=
  ∀ (r : ℕ) (_ : Fact r.Prime) (x : ℂ), x^r=1 → ∃ u : S, e u=x ∧ u^r=1

theorem child (hr : Roots e) (hd : d≠0) (i : Fin p) :
    ∃ u : S, u^p=1 ∧ Pulling e u d
       (node p (some i) ∘ dil (p*d) (mul_ne_zero hp.out.ne_zero hd)) := by
  let x := Complex.exp (2*Real.pi*Complex.I*(i.val:ℂ)/p)
  have hn : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hx : x^p=1 := by
    unfold x
    rw [←Complex.exp_nat_mul,mul_div_cancel₀ _ hn,
      mul_comm _ (i.val:ℂ),Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
  obtain ⟨u,hu,hp'⟩ := hr p hp x hx
  refine ⟨u,hp',hd,?_,?_⟩
  · have h : node p (some i) = tile p (some (i.val:ZMod p)) := by
      funext z
      apply UpperHalfPlane.ext
      rw [north,ZMod.val_natCast_of_lt i.isLt]
      rfl
    rw [h]
    exact (tile_tendsto _).comp (dil_formula e (mul_ne_zero hp.out.ne_zero hd)).inf
  intro z
  rw [Function.comp_apply,hu]
  unfold x Periodic.qParam
  rw [←Complex.exp_nat_mul,←Complex.exp_add]
  change Complex.exp (_ * ((((p*d:ℕ):ℂ)*(z:ℂ)+i.val)/p) / _) = Complex.exp _
  congr 1
  push_cast
  field_simp
  ring

variable [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
    [CharP K p] [CharP k p] {u : ZMod p}

lemma points_of_pow {P Q : Fiber K u} {A B : Coord K}
    (h : Shows A P) (j : Shows B Q) (hb : ∀ i, B i = A i ^ p) :
    Q=frob K u P := by
  by_cases hP : P=0
  · rw [hP,map_zero]
    exact j.z.mp ((hb 2).trans (by rw [h.z.mpr hP,zero_pow hp.out.ne_zero]))
  have hQ : Q ≠ 0 := mt j.z.mpr (by rw [hb];exact pow_ne_zero _ (mt h.z.mp hP))
  have hx : xx Q = (xx P)^p := by
    rw [(j.read hQ).1,(h.read hP).1,hb,hb,div_pow]
  have hy : yy Q = (yy P)^p := by
    rw [(j.read hQ).2,(h.read hP).2,hb,hb,div_pow]
  cases P with
  | zero => exact (hP rfl).elim
  | some a b hp' =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some c d hq => exact (Affine.Point.some.injEq ..).mpr ⟨hx,hy⟩

def displays (A : Coord IntCoord) (hd : d≠0) (P : Fiber K u) : Prop :=
  Shows (fun i => algebraMap (PowerSeries k) K (reduced k (A i) d hd)) P

lemma further {P Q : Fiber K u} {A : Coord IntCoord} {hd : d≠0}
    (h : displays (k:=k) A hd P)
    (j : displays (k:=k) A (mul_ne_zero hp.out.ne_zero hd) Q) :
    Q=frob K u P := by
  apply points_of_pow h j
  intro i
  rw [reduced_frob,map_pow]

lemma reduce_root (π : S →+* k) {x : S} (h : x^p=1) : π x=1 := by
  apply (frobenius k p).injective
  rw [map_one,frobenius_def,←map_pow,h,map_one]

lemma dil_tile (hd : d≠0) (z : ℍ) :
    dil (p*d) (mul_ne_zero hp.out.ne_zero hd) z=dil d hd (tile p none z) := by
  apply UpperHalfPlane.ext
  rw [show ((dil (p*d) _ z):ℂ) = ((p*d:ℕ):ℂ)*(z:ℂ) from rfl,
      show ((dil d hd (tile p none z)):ℂ)=(d:ℂ)*((tile p none z):ℂ) from rfl,south]
  push_cast
  ring

end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.child
#print axioms DotsCurve.FrobProof.Triples.further
#print axioms DotsCurve.FrobProof.Triples.points_of_pow
end

/-! Red81c. In the actual special fibre, at a new prime p the north
branches have multiplicity p, the south branch contributes Frob²,
and the centre is Frob. This is an identity of points over k((s)),
not an assertion that their derivatives are zero. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace DotsCurve.FrobProof.Triples
open Center.Receiver.CM.QSeries.Wheel UpperHalfPlane Filter Function
open Inert DotsMod.Projector TateImage
open scoped Classical

variable {S k K : Type} [CommRing S] [Field k] [Field K] {e : S →+* ℂ}
    {π : S →+* k} {p d q : ℕ}
    [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
    {c : ℂ} {u : k} {v : K}
    {A : Coord IntCoord} {F : ℍ → Points c}

def sumAt (m : ℚ) (q : ℕ) [Fact q.Prime] (F : ℍ → Points c)
    (d : ℕ) (hd : d≠0) : ℍ → Points c :=
  (∑ i : Option (Fin q), F ∘ node q i ∘ dil d hd) -
    pointTrace m q • (F ∘ dil d hd)

lemma Chart.older (h : Chart A F) (D : System e π c u v)
    (ht : Anchor D.diagram) (hr : Roots e)
    (hy : ((PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 1)):ℤ):k)≠0)
    [hq : Fact q.Prime] (m : ℚ) (hd : d≠0) (hq' : q∣d) :
    ∃ P : Points v, Pass D.diagram (sumAt m q F d hd) P := by
  have he (i : Option (Fin q)) : ∃ P : Points v,
      Pass D.diagram (F ∘ node q i ∘ dil d hd) P := by
    cases i with
    | none =>
      have hx : node q none ∘ dil d hd = dil (q*d) (mul_ne_zero hq.out.ne_zero hd) := by
        funext z
        apply UpperHalfPlane.ext
        change (q:ℂ)*((d:ℂ)*(z:ℂ))=((q*d:ℕ):ℂ)*(z:ℂ)
        rw [Nat.cast_mul,mul_assoc]
      rw [hx]
      obtain ⟨P,hP⟩ := h.realize D hy (dil_formula e (mul_ne_zero hq.out.ne_zero hd))
      exact ⟨P,_,hP⟩
    | some i =>
      obtain ⟨n,rfl⟩ := hq'
      obtain ⟨a,_,ha⟩ := child hr (right_ne_zero_of_mul hd) i
      obtain ⟨P,hP⟩ := h.realize D hy ha
      exact ⟨P,_,hP⟩
  choose P hP using he
  obtain ⟨Q,hQ⟩ := h.realize D hy (dil_formula e hd)
  have hs := Pass.sum Finset.univ (fun i => F ∘ node q i ∘ dil d hd) P ht (fun i _ => hP i)
  have hl : Pass D.diagram (F ∘ dil d hd) Q := ⟨_,hQ⟩
  unfold sumAt
  rw [sub_eq_add_neg]
  exact ⟨_,hs.add (hl.zsmul ht (pointTrace m q)).neg ht⟩

variable [hp : Fact p.Prime] [CharP K p] [CharP k p]
    (m : ℚ)

theorem Chart.newprime (h : Chart A F)
    (D : System e π c u (subfield K (muBar m p)))
    (ht : Anchor D.diagram) (hr : Roots e)
    (hy : ((PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 1)):ℤ):k)≠0)
    (hl : 2<p) (hΔ : (E (subfield K (muBar m p))).Δ ≠ 0)
    (hd : d≠0) :
    Pass D.diagram (sumAt m p F (p*d) (mul_ne_zero hp.out.ne_zero hd)) 0 := by
  have hd' := mul_ne_zero hp.out.ne_zero hd
  obtain ⟨P,_,hP⟩ := h.unit_twist D hy (dil_formula e hd) (map_one π)
  obtain ⟨Q,hQ,hq⟩ := h.unit_twist D hy (dil_formula e hd') (map_one π)
  obtain ⟨R,hR,hg⟩ := h.unit_twist D hy
    (dil_formula e (mul_ne_zero hp.out.ne_zero hd')) (map_one π)
  have eqQ := further (k:=k) (hd:=hd) (A:=A) hP hq
  have eqR := further (k:=k) (hd:=hd') (A:=A) hq hg
  have hn (i : Fin p) : Pass D.diagram (F ∘ node p (some i) ∘ dil (p*d) hd') P := by
    obtain ⟨a,ha,he⟩ := child hr hd i
    obtain ⟨T,ht',ht''⟩ := h.unit_twist D hy he (reduce_root π ha)
    rw [show P=T from hP.eq.symm.trans ht''.eq]
    exact ht'
  have hn' := Pass.sum Finset.univ (fun i : Fin p => F ∘ node p (some i) ∘ dil (p*d) hd') (fun _ : Fin p => P) ht (fun i _ => hn i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hn'
  have hh : node p none ∘ dil (p*d) hd' =
      dil (p*(p*d)) (mul_ne_zero hp.out.ne_zero hd') := by
    funext z
    apply UpperHalfPlane.ext
    change (p:ℂ)*(((p*d:ℕ):ℂ)*(z:ℂ))=
      ((p*(p*d):ℕ):ℂ)*(z:ℂ)
    rw [Nat.cast_mul p (p*d),mul_assoc]
  rw [sumAt,Fintype.sum_option,hh,sub_eq_add_neg]
  have hsum := (hR.add hn' ht).add (hQ.zsmul ht (pointTrace m p)).neg ht
  rwa [eqR,eqQ,counted m hl hΔ P,add_neg_cancel] at hsum

end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.Chart.older
#print axioms DotsCurve.FrobProof.Triples.Chart.newprime
end
