import ReciprocalSums.ModularProjectors.GoodWord
import ReciprocalSums.Diophantine.TameEdges
import ReciprocalSums.Diophantine.PrimitiveProjective
import ReciprocalSums.CMForms.CMCuspDiff
import ReciprocalSums.ModularProjectors.GoodSpan

/-! Use the actual valuation ring above the prime. The auxiliary
section is obtained in that same ring, never by assuming a rational
point or by imposing a new congruence on the prime. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof.Triples
open WeierstrassCurve Filter ReciprocalSums.Frobenius ReciprocalSums.Selmer Good TateImage
open scoped Classical
variable {S k K : Type} [CommRing S] [Field k] [Field K]
  {e : S →+* ℂ} {π : S →+* k}
  [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
  {c : ℂ} {u : k} {v : K}

private lemma exists_show {w x y : k} (h : y^2=x*(x-1)*(x-w))
    (h' : 2*y≠0) : ∃ P : Points w, Shows ![x,y,1] P ∧ P≠0 ∧ yy P≠yy (-P) := by
  have hn : (E w).Nonsingular x y := by
    rw [Affine.nonsingular_iff']
    exact ⟨equation.mpr h,Or.inr (by simpa only [E,zero_mul,add_zero] using h')⟩
  have hs : (model w).Nonsingular ![x,y,1] :=
    (Projective.nonsingular_some ..).mpr hn
  refine ⟨.some x y hn,⟨hs,Projective.Point.toAffine_some hs⟩,?_⟩
  constructor
  · intro h0
    cases h0
  rw [yy_neg]
  change y ≠ -y
  exact fun he => h' (by rw [two_mul,← eq_neg_iff_add_eq_zero ];exact he)

theorem System.anchor (D : System e π c u v) {x y : S}
    (h : y^2=x*(x-1)*(x-D.par)) (h' : 2*π y ≠ 0) : Anchor D.diagram := by
  have hen : 2*e y≠0 := by
    intro hs
    have h0 : 2*y=0 := D.injective (by rw [map_mul,map_ofNat,map_zero];exact hs)
    exact h' (by simpa only [map_mul,map_ofNat,map_zero] using congrArg π h0)
  obtain ⟨P,hP,_⟩ := exists_show (x:=e x) (w:=c)
    (by rw [←D.complex,←map_pow,h]; simp) hen
  obtain ⟨Q,hQ,hQ0,hQn⟩ := exists_show (x:=π x) (w:=u)
    (by rw [←D.residual,←map_pow,h];simp) h'
  let A : Coord (analytic e) := ![analytic.fixed e x,analytic.fixed e y,1]
  have ht : ∀ᶠ z in D.diagram.loc, Shows (D.diagram.read z ∘ A) P := by
    refine Eventually.of_forall fun z => ?_
    have he : D.diagram.read z ∘ A = ![e x,e y,1] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact map_one _
    rwa [he]
  have hc : Shows (D.diagram.base ∘ A) Q := by
    have hrel (a : S) : D.diagram.base (analytic.fixed e a)=π a := by
      change analytic.close e π (analytic.fixed e a)=_
      rw [analytic.closes]
      change π (PowerSeries.constantCoeff (PowerSeries.C a))=π a
      rw [PowerSeries.constantCoeff_C]
    have he : D.diagram.base ∘ A = ![π x,π y,1] := by
      funext i
      fin_cases i
      · exact hrel _
      · exact hrel _
      · exact map_one _
    rwa [he]
  obtain ⟨R,hR⟩ := specialize D.diagram ht Q hc
  exact ⟨A,_,Q,R,hR,hQ0,hQn⟩

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (ρ : ZI →+* k) (ι : AA →+* ℂ)

include p in
private lemma store_pow {x : AA} {y : store ρ} {n : ℕ}
    (h : x^n=inc ρ y) (hn : 0<n) (h' : drop ρ y≠0) :
    ∃ r : store ρ, inc ρ r=x ∧ r^n=y ∧ drop ρ r≠0 := by
  obtain ⟨u,hu,hs⟩ := TameLine.unit_of_pow (q:=p) hn
    (show Sp ρ (x^n) (drop ρ y) by rw [h];exact spec ρ y) h'
  let r : store ρ := ⟨x,mem_store.mpr ⟨u,hs⟩⟩
  refine ⟨r,rfl,?_,?_⟩
  · apply Subtype.ext
    exact h
  · rw [show drop ρ r=u from (spec ρ r).unique hs]
    exact hu

include p in
theorem store_roots : Roots (ι.comp (inc ρ)) := by
  classical
  intro l hl x hx
  have hr : x ∈ ι.range := by
    apply (IsAlgClosed.splits ((Polynomial.X:Polynomial AA)^l-1)).mem_range_of_isRoot
    · intro h
      have he := congrArg (Polynomial.eval 0) h
      simp [zero_pow hl.out.ne_zero] at he
    · simp [Polynomial.IsRoot,hx]
  obtain ⟨z,hz⟩ := hr
  have he : z^l = inc ρ 1 := ι.injective (by rw [map_pow,hz,hx,map_one,map_one])
  obtain ⟨r,e,h,_⟩ := store_pow (p:=p) ρ he hl.out.pos (by rw [map_one];exact one_ne_zero)
  exact ⟨r,by rw [RingHom.comp_apply,e,hz],h⟩

theorem actual_anchor (D : System (ι.comp (inc ρ)) (drop ρ) c u v)
    (hl : 3<p) : Anchor D.diagram := by
  have two : (2:k)≠0 := by
    simpa only [Nat.cast_ofNat] using (show ((2:ℕ):k)≠0 from fun h =>
      (Nat.not_dvd_of_pos_of_lt (by decide) (show 2<p by omega))
        ((CharP.cast_eq_zero_iff k p 2).mp h))
  have three : (3:k)≠0 := by
    simpa only [Nat.cast_ofNat] using (show ((3:ℕ):k)≠0 from fun h =>
      (Nat.not_dvd_of_pos_of_lt (by decide) hl) ((CharP.cast_eq_zero_iff k p 3).mp h))
  obtain ⟨x,hx⟩ : ∃ x : store ρ, drop ρ (x*(x-1)*(x-D.par))≠0 := by
    by_cases h : drop ρ D.par = 2
    · refine ⟨3,?_⟩
      simp only [map_mul,map_sub,map_one,map_ofNat,h]
      rw [show (3:k)-1=2 by ring,show (3:k)-2=1 by ring,mul_one]
      exact mul_ne_zero three two
    refine ⟨2,?_⟩
    simp only [map_mul,map_sub,map_one,map_ofNat]
    rw [show (2:k)-1=1 by ring,mul_one]
    exact mul_ne_zero two (sub_ne_zero.mpr (Ne.symm h))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (inc ρ (x*(x-1)*(x-D.par)))
    (show 0<2 by decide)
  obtain ⟨r,_,hr,hn⟩ := store_pow (p:=p) ρ hz (by decide) hx
  exact D.anchor hr (mul_ne_zero two hn)

end ReciprocalSums.EllipticCurves.FrobProof.Triples
end

/-! Honest leading order of a lifted elliptic point in the
coordinate -X/Y. All limits are taken in the full half-plane filter;
a nonzero leading coefficient is not inferred from a truncation. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof.Triples
open Center.Receiver Center.Receiver.CM Center.Receiver.CM.QSeries
open Center.Receiver.CM.Return.Landing ReciprocalSums.ModularForms.Projector
open UpperHalfPlane Filter Function PeriodPair ReciprocalSums.Selmer
open scoped Topology Classical

variable {b : ℕ → ℂ} {F : ℍ → ℂ} {n d : ℕ} {a : ℂ}

def Lead (f : ℍ → ℂ) (j : ℕ) (v : ℂ) :=
  Tendsto (fun z => f z / qt z ^ j) atImInfty (𝓝 v)

theorem lead_of_series (h : series b F) (hb : ∀ i<n,b i=0) : Lead F n (b n) := by
  induction n generalizing b F with
  | zero => simpa only [Lead,pow_zero,div_one] using h.limit
  | succ n ih =>
    have he := ih h.tail (fun i hi => hb (i+1) (Nat.succ_lt_succ hi))
    have eq : b 0 = 0 := hb _ (Nat.succ_pos _)
    unfold Lead at he ⊢
    simpa only [eq,sub_zero,div_div,pow_succ'] using he

theorem Lead.lower (h : Lead F n a) {j : ℕ} (hj : j<n) : Lead F j 0 := by
  have hq : Tendsto (fun z : ℍ => qt z) atImInfty (𝓝 0) :=
    qt_zero.mono_right nhdsWithin_le_nhds
  have he := Tendsto.mul h (hq.pow (n-j))
  rw [zero_pow (by omega : n-j≠0),mul_zero] at he
  apply he.congr
  intro z
  have ht : qt z≠0 := Complex.exp_ne_zero _
  rw [show (qt z)^n=(qt z)^j*(qt z)^(n-j) by rw [←pow_add,Nat.add_sub_of_le hj.le]]
  field_simp

theorem Lead.read (h : Lead F n a) (hb : series b F) :
    b n=a ∧ ∀ i<n,b i=0 := by
  have hd (i : ℕ) (hi : i<n) : b i=0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      exact tendsto_nhds_unique (lead_of_series hb (fun j hj =>
        ih j hj (lt_trans hj hi))) (h.lower hi)
  exact ⟨tendsto_nhds_unique (lead_of_series hb hd) h,hd⟩

lemma Lead.after_dil (h : Lead F n a) (hd : d≠0) :
    Lead (F ∘ dil d hd) (d*n) a := by
  obtain ⟨_,ht,he⟩ := dil_formula (Int.castRingHom ℂ) hd
  have hu (z : ℍ) : qt (dil d hd z)=(qt z)^d := by
    simpa only [qt,Periodic.qParam,Complex.ofReal_one,div_one,map_one,one_mul] using he z
  unfold Lead at h ⊢
  have ht' := h.comp ht
  simpa only [Function.comp_def,hu,pow_mul] using ht'

variable {L : PeriodPair} {α β : ℂ} {m : ℚ}
    (E : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))

def ratio {L : PeriodPair} {α : ℂ} (t : ℂ) : ℂ :=
  -2*(WP.pol L t-t^2*℘[L] α)/WP.dp L t

theorem ratio_limit :
    Tendsto (ratio (L:=L) (α:=α)) (𝓝 0) (𝓝 1) := by
  have h : Tendsto (WP.pol L) (𝓝 0) (𝓝 1) := by
    simpa only [WP.pol_zero] using (WP.pol_a L).continuousAt.tendsto
  have g : Tendsto (WP.dp L) (𝓝 0) (𝓝 (-2)) := by
    simpa only [WP.dp_zero] using (WP.dp_a L).continuousAt.tendsto
  have t : Tendsto (fun z : ℂ => z^2 * ℘[L] α) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_pow (by decide : 2≠0),zero_mul] using
      (((tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0)).pow 2).mul_const (℘[L] α))
  have hu := ((h.sub t).const_mul (-2)).div g (by norm_num)
  rw [sub_zero,mul_one,div_self (by norm_num : (-2:ℂ)≠0)] at hu
  exact hu

theorem tan_raw (t : ℂ) (ht : t ∉ L.lattice) :
    tau (periodMap E he t) = E.r*t*ratio (L:=L) (α:=α) t := by
  have ht' : t≠0 := fun e => ht (e.symm ▸ L.lattice.zero_mem)
  have hu : (ReciprocalSums.EllipticCurves.E (m:ℂ)).Nonsingular (WP.x L α β t) (E.y t) := by
    rw [←he];exact E.regular ht
  have hp : periodMap E he t = .some _ _ hu :=
    congrArg (onPoints (RingHom.id ℂ) (m:=WP.lam L α β) (n:=(m:ℂ)) he) (E.off ht)
  rw [hp,ratio,WP.pol_nb L ht',WP.dp_nb L ht']
  change -(WP.x L α β t)/E.y t = _
  rw [WP.x,ReciprocalSums.ComplexMultiplication.Analytic.Mark.y,←E.sq]
  have hr := E.rne
  by_cases hy : ℘'[L] t=0
  · simp [hy]
  field_simp

theorem tangent (h : Lead F n a) (hn : 0<n) (ha : a≠0) :
    Lead (fun z => tau (periodMap E he (F z))) n (E.r*a) := by
  have ht : Tendsto F atImInfty (𝓝 0) := by
    simpa only [Lead,pow_zero,div_one] using h.lower hn
  have hn' : ∀ᶠ z : ℍ in atImInfty, F z ∉ L.lattice := by
    have hv := ht (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    have hx : ∀ᶠ z : ℍ in atImInfty, F z / qt z^n≠0 := Tendsto.eventually_ne h ha
    filter_upwards [hv,hx] with z hz hx'
    exact fun hm => hz ⟨hm,fun h₀ => hx' (by rw [show F z=0 from h₀,zero_div])⟩
  have hr := Tendsto.mul (Tendsto.const_mul E.r h)
    ((ratio_limit (L:=L) (α:=α)).comp ht)
  rw [mul_one] at hr
  apply hr.congr'
  filter_upwards [hn'] with z hz
  simp only [Function.comp_apply,tan_raw E he _ hz];ring

end ReciprocalSums.EllipticCurves.FrobProof.Triples
end

/-! Comparing one leading order in the *primitive homogeneous*
presentation. This applies even to signed sums whose coefficients and
primitive presentation depend on p.  Only one old rational leading
coefficient must be a unit at this point. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof.Triples
open ReciprocalSums.ModularForms.Projector UpperHalfPlane Filter PowerSeries Function Inert
open Center.Receiver Center.Receiver.CM Center.Receiver.CM.Return.Landing
open analytic
open scoped Classical Topology
variable {S k K : Type} [CommRing S] [Field k] [Field K]
    [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
    {e : S →+* ℂ} {π : S →+* k} {p : ℕ} [Fact p.Prime] [CharP K p]
    {u : k} {w : ZMod p} {c : ℂ} {F : ℍ → Points c} {P : Fiber K w}

private lemma series_coord (A : analytic e) :
    series (fun n => e (coeff n (formal e A))) (fun z => evalZ e z A) := by
  intro z
  simpa only [coeff_map,Periodic.qParam,Complex.ofReal_one,div_one,QSeries.qt]
    using series_at A z

theorem System.first (D : System e π c u (subfield K w)) {n : ℕ} {a : S}
    (hn : 0<n) (hp : n<p) (h : Pass D.diagram F P)
    (ha : Lead (fun z => tau (F z)) n (e a)) (hu : π a≠0) :
    First k P := by
  obtain ⟨A,hA⟩ := h
  have hy : close e π (A 1)≠0 := hA.centre.at_zero.2.1
  have hl : Lead (fun z => evalZ e z (A 0)) n
      (-(e a)*e (constantCoeff (formal e (A 1)))) := by
    unfold Lead at ha ⊢
    refine (ha.neg.mul (limit (A 1))).congr' ?_
    have he := D.diagram.open_ne _ hy
    filter_upwards [hA.tail,he] with z hz he'
    have eq : tau (F z) = -evalZ e z (A 0)/evalZ e z (A 1) := hz.tangent he'
    change evalZ e z (A 1)≠0 at he'
    rw [eq]
    field_simp
  obtain ⟨he,hz⟩ := hl.read (series_coord (A 0))
  have ht : coeff n (formal e (A 0)) = -a*constantCoeff (formal e (A 1)) := by
    apply D.injective
    rw [map_mul,map_neg];exact he
  apply leading (D.reads hA) hA.centre.at_zero.2.1 hn hp
  change order (PowerSeries.map π (formal e (A 0)))=n
  apply order_eq_nat.mpr
  rw [closes] at hy
  constructor
  · rw [coeff_map,ht,map_mul,map_neg]
    exact mul_ne_zero (neg_ne_zero.mpr hu) hy
  intro i hi
  have hx : coeff i (formal e (A 0))=0 := D.injective ((hz i hi).trans (map_zero _).symm)
  rw [coeff_map,hx,map_zero]

/-- Rational units measured in the same integral specialization. -/
def Preserved (e : S →+* ℂ) (π : S →+* k) (z : ℚ) : Prop :=
  ∃ a : S, e a=(z:ℂ) ∧ π a≠0

lemma Preserved.scale [CharP k p] {t : ℤ} {r : ℚ}
    (h : Preserved e π r) (ht : ¬(p:ℤ)∣t) : Preserved e π (t*r) := by
  obtain ⟨a,ha,hb⟩ := h
  refine ⟨t*a,by push_cast; rw [map_mul,map_intCast,ha],?_⟩
  rw [map_mul,map_intCast]
  exact mul_ne_zero (fun hz => ht ((CharP.intCast_eq_zero_iff k p t).mp hz)) hb

variable {m : ℚ} {L : PeriodPair} {α β : ℂ}
    (E : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))

theorem System.first_of_series
    (D : System e π (m:ℂ) u (subfield K w))
    {b : ℕ → ℚ} {f : ℍ → ℂ} (h : series (fun j => (b j:ℂ)/E.r) f)
    {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) (hp : d*n < p)
    (hz : ∀ j<n,b j=0) (hu : Preserved e π (b n))
    (hP : Pass D.diagram (fun z => periodMap E he (f (dil d hd z))) P) :
    First k P := by
  obtain ⟨a,ha,ha'⟩ := hu
  have hbn : (b n:ℂ) ≠ 0 := by
    rw [←ha]; exact fun e₀ => ha' (by rw [D.injective (e₀.trans (map_zero _).symm),map_zero])
  have h₀ := lead_of_series h (fun j hj => by rw [hz j hj,Rat.cast_zero,zero_div])
  have h₁ := tangent E he h₀ (Nat.pos_of_ne_zero hn) (div_ne_zero hbn E.rne)
  rw [mul_div_cancel₀ _ E.rne,←ha] at h₁
  exact D.first (Nat.pos_of_ne_zero (mul_ne_zero hd hn)) hp hP (h₁.after_dil hd) ha'

end ReciprocalSums.EllipticCurves.FrobProof.Triples
end
