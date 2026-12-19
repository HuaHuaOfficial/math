import ReciprocalSums.KummerTheory.Orbit

/-! Descent of the whole old isogeny between signed neighbours.
The same fourth-order test point detects the square AND cube of the
normalization. No condition at two is imposed on the old degree. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.ComplexMultiplication.Norm (Cover)
open ReciprocalSums.Selmer ReciprocalSums.Frobenius WeierstrassCurve
open scoped Classical

variable {ι : AA →+* ℂ} {N : ℕ} [NeZero N]

structure Edge (ι : AA →+* ℂ) (N : ℕ) where
  L : PeriodPair
  M : PeriodPair
  a : ℂ
  b : ℂ
  d : ℂ
  e : ℂ
  A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b
  D : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M d e
  C : Cover L M (ZMod N)

namespace Edge
variable (F : Edge ι N)

abbrev source (t : grid F.L) : Points F.A.μ := F.A.D.table ι F.A.eq t
abbrev target (t : grid F.L) : Points F.D.μ := F.D.D.table ι F.D.eq (forward F.C t)
abbrev origin : grid F.L := base F.C F.D
abbrev ker (j : ZMod N) : grid F.L := shift F.C j
abbrev sx (t : grid F.L) := traceX F.C F.A t
abbrev sy (t : grid F.L) := traceY F.C F.A t
def ratio : AA := (comparison F.C F.A F.D).choose

theorem ratio_info : F.ratio≠0 ∧ ι F.ratio=F.D.D.r/F.A.D.r :=
  ⟨(comparison F.C F.A F.D).choose_spec.1,(comparison F.C F.A F.D).choose_spec.2.1⟩

theorem law (t : grid F.L) :
    (F.target t=0 ↔ ∃ j, F.source t=F.source (F.ker j)) ∧
    (F.target t≠0 → F.ratio^2*(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (F.target t)).1=F.sx t-F.sx F.origin ∧
      F.ratio^3*(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (F.target t)).2=F.sy t) :=
  (comparison F.C F.A F.D).choose_spec.2.2 t

variable {F} {G : Edge ι N} {g : GI}
  {ha : g F.A.μ=G.A.μ} {hd : g F.D.μ=G.D.μ}

structure Link (F G : Edge ι N) (g : GI) (ha : g F.A.μ=G.A.μ) : Prop where
  kernel : ∀ j, onPoints g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha
    (F.source (F.ker j))=G.source (G.ker j)
  base : onPoints g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha (F.source F.origin)=G.source G.origin

structure Transport (F G : Edge ι N) (g : GI) (ha : g F.A.μ=G.A.μ) (hd : g F.D.μ=G.D.μ)
    : Prop extends Link F G g ha where
  norm : g F.ratio=G.ratio
  centre : g (F.sx F.origin)=G.sx G.origin
  total : ∀ t u, onPoints g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha (F.source t)=G.source u →
    g (F.sx t)=G.sx u ∧ g (F.sy t)=G.sy u ∧
    onPoints g.toRingHom (m:=F.D.μ) (n:=G.D.μ) hd (F.target t)=G.target u

private theorem pair_map {m n : AA} (he : g m=n) {P : Points m} {Q : Points n}
    (h : onPoints g.toRingHom (m:=m) (n:=n) he P=Q) :
    g (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).1=(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair Q).1 ∧
    g (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).2=(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair Q).2 := by
  subst Q
  cases P with
  | zero => exact ⟨map_zero g,map_zero g⟩
  | some => exact ⟨rfl,rfl⟩

private theorem detect {m : AA} {P Q : Points m} (hp : P≠0) (hq : Q≠0)
    (hx : (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).1=(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair Q).1)
    (hy : (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).2=(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair Q).2) : P=Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some => rw [Affine.Point.some.injEq];exact ⟨hx,hy⟩

private theorem active (G : Edge ι N) (t : grid G.L) (h : (2:ℕ) • G.target t≠0) :
    G.target t≠0 ∧ (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (G.target t)).1≠0 ∧
      (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (G.target t)).2≠0 := by
  generalize G.target t=P at h ⊢
  refine ⟨fun e => h (by rw [e,smul_zero]),?_⟩
  cases P with
  | zero => exact (h (smul_zero _)).elim
  | some x y hy =>
    have hn : y≠0 := by
      intro h'
      apply h
      rw [two_smul]
      exact Affine.Point.add_of_Y_eq rfl (by rw [neg_y,h',neg_zero])
    change x≠0 ∧ y≠0
    refine ⟨?_,hn⟩
    intro h'
    have he := (smooth G.D.nz G.D.no).mp hy
    rw [h',zero_mul,zero_mul] at he
    exact hn (sq_eq_zero_iff.mp he)

theorem Link.traces (h : Link F G g ha) {t : grid F.L} {u : grid G.L}
    (hp : onPoints g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha (F.source t)=G.source u) :
    g (F.sx t)=G.sx u ∧ g (F.sy t)=G.sy u := by
  have move (j : ZMod N) :
      onPoints g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha
        (F.source (t+F.ker j))=G.source (u+G.ker j) := by
    unfold source
    rw [map_add,map_add]
    exact (onPoints_add g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha (F.source t) (F.source (F.ker j))).trans
      (congrArg₂ (fun x y : Points G.A.μ => x+y) hp (h.kernel j))
  unfold sx sy traceX traceY
  rw [map_sum,map_sum]
  exact ⟨Finset.sum_congr rfl (fun j _ => (pair_map ha (move j)).1),
    Finset.sum_congr rfl (fun j _ => (pair_map ha (move j)).2)⟩

theorem Link.sign (h : Link F G g ha) {t : grid F.L} {u : grid G.L}
    (hp : onPoints g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha (F.source t)=G.source u)
    (hr : onPoints g.toRingHom (m:=F.D.μ) (n:=G.D.μ) hd (F.target t)=G.target u)
    (hu : (2:ℕ) • G.target u≠0) : g F.ratio=G.ratio := by
  obtain ⟨hne,hx,hy⟩ := active G u hu
  have hn : F.target t≠0 := fun e => hne (hr.symm.trans
    ((congrArg (onPoints g.toRingHom (m:=F.D.μ) (n:=G.D.μ) hd) e).trans
      (onPoints_zero g.toRingHom (m:=F.D.μ) (n:=G.D.μ) hd)))
  obtain ⟨h₁,h₂⟩ := (F.law t).2 hn
  obtain ⟨h₃,h₄⟩ := (G.law u).2 hne
  have hs := congrArg g h₁
  have hc := congrArg g h₂
  rw [map_mul,map_pow,(pair_map hd hr).1,map_sub,(h.traces hp).1,
      (h.traces h.base).1,←h₃] at hs
  rw [map_mul,map_pow,(pair_map hd hr).2,(h.traces hp).2,←h₄] at hc
  have hsq := mul_right_cancel₀ hx hs
  have hcu := mul_right_cancel₀ hy hc
  apply mul_left_cancel₀ (pow_ne_zero 2 G.ratio_info.1)
  rw [←pow_succ,←hsq,←pow_succ]
  exact hcu

theorem Link.extend (h : Link F G g ha) (hd : g F.D.μ=G.D.μ)
    (hs : g F.ratio=G.ratio) : Transport F G g ha hd := by
  have hb := (h.traces h.base).1
  refine ⟨h,hs,hb,?_⟩
  intro t u hp
  obtain ⟨hx,hy⟩ := h.traces hp
  refine ⟨hx,hy,?_⟩
  have he : G.target u=0 ↔ F.target t=0 := by
    rw [(G.law u).1,(F.law t).1]
    apply exists_congr
    intro j
    rw [←hp,←h.kernel j]
    exact (onPoints_injective g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha).eq_iff
  by_cases ht : F.target t=0
  · rw [ht,he.mpr ht]
    exact onPoints_zero g.toRingHom (m:=F.D.μ) (n:=G.D.μ) hd
  have hu : G.target u≠0 := mt he.mp ht
  have hn : onPoints g.toRingHom (m:=F.D.μ) (n:=G.D.μ) hd (F.target t)≠0 :=
    fun e => ht (onPoints_injective g.toRingHom hd
      (e.trans (onPoints_zero g.toRingHom (m:=F.D.μ) (n:=G.D.μ) hd).symm))
  obtain ⟨h₁,h₂⟩ := (F.law t).2 ht
  obtain ⟨h₃,h₄⟩ := (G.law u).2 hu
  have h₅ := congrArg g h₁
  have h₆ := congrArg g h₂
  obtain ⟨h₇,h₈⟩ := pair_map hd (P:=F.target t) rfl
  rw [map_mul,map_pow,hs,h₇,map_sub,hx,hb,←h₃] at h₅
  rw [map_mul,map_pow,hs,h₈,hy,←h₄] at h₆
  exact detect hn hu (mul_left_cancel₀ (pow_ne_zero 2 G.ratio_info.1) h₅)
    (mul_left_cancel₀ (pow_ne_zero 3 G.ratio_info.1) h₆)

end Edge

variable {L M : PeriodPair} {a b d e : ℂ} {k : Type} [Field k]
    {ρ : ZI →+* k} {q : ℕ} [Fact q.Prime] [CharP k q]
    {A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b} {D : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M d e}
    {C : Cover L M (ZMod N)} {S : Rays ρ q A} {T : Rays ρ q D}
    {i j : Option (ZMod q)} {g : GI}

def edge (C : Cover L M (ZMod N)) (S : Rays ρ q A) (T : Rays ρ q D)
    (hn : ¬q∣N) (i : Option (ZMod q)) : Edge ι N where
  L := neighbour L i
  M := neighbour M (direction (qray C i))
  a := a
  b := b
  d := d
  e := e
  A := S.B i
  D := T.B (direction (qray C i))
  C := across C A D hn i

theorem Both.link (h : Both C S T g i j) (hq : 2<q) (hn : ¬q∣N) :
    Edge.Link (edge C S T hn i) (edge C S T hn j) g h.1.choose := by
  constructor
  · intro x
    exact h.1.choose_spec (shift C x) ⟨N,hn,rep_period C x⟩
  · have h₂ : ¬q∣2 := fun he => hq.not_ge (Nat.le_of_dvd (by decide) he)
    have ho : PrimeGrid q (base C D) := by
      refine ⟨2*N,fun he => ((Fact.out : q.Prime).dvd_mul.mp he).elim h₂ hn,?_⟩
      change (2*N) • d ∈ L.lattice
      rw [mul_comm,mul_smul,two_smul]
      exact mult_period C D.D.ta
    exact h.1.choose_spec (base C D) ho

omit [NeZero N] in
private theorem fourth {P : PeriodPair} (U : Cover M P (ZMod q))
    (H : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι P d e) (h4 : ¬q∣4) :
    (2:ℕ) • H.D.table ι H.eq (forward U (divide M 4 (pick M 4 (1,0))))≠0 := by
  rw [←push_entry]
  intro he
  have hw := H.independent 4 (show
      H.entry 4 ((2:ℕ) • push (inc U) 4 (1,0))=H.entry 4 0 by
    rw [map_nsmul,he,map_zero])
  rw [←map_nsmul,←map_zero (push (inc U) 4)] at hw
  have hz : (2:ℕ) • (1:ZMod 4)=0 := congrArg Prod.fst ((push_old U h4).1 hw)
  exact (by decide : (2:ℕ) • (1:ZMod 4)≠0) hz

/-- No ratio is supplied, and a fourth-order point on the old target
is lifted through the old N-cover, so it is still old (order dividing 4N). -/
theorem Both.transfer (h : Both C S T g i j) (hq : 2<q) (hn : ¬q∣N) :
    Edge.Transport (edge C S T hn i) (edge C S T hn j) g h.1.choose h.2.choose := by
  let F := edge C S T hn i
  let G := edge C S T hn j
  have h₂ : ¬q∣2 := fun he => hq.not_ge (Nat.le_of_dvd (by decide) he)
  have h₄ : ¬q∣4 := fun he => ((Fact.out : q.Prime).dvd_mul.mp
      (show q∣2*2 from he)).elim h₂ h₂
  let z := divide M 4 (pick M 4 (1,0))
  have hz : (4:ℕ) • (z:ℂ) ∈ M.lattice :=
    (D.D.order ι D.eq z 4).mp (D.torsion (1,0))
  have hw : PrimeGrid q (back C z) := by
    refine ⟨N*4,fun he => ((Fact.out : q.Prime).dvd_mul.mp he).elim hn h₄,?_⟩
    rw [mul_smul]
    exact mult_period C hz
  let t := forward (A.coverRay i) (back C z)
  let u := forward (A.coverRay j) (back C z)
  have hp : onPoints g.toRingHom (m:=F.A.μ) (n:=G.A.μ) h.1.choose (F.source t)=G.source u :=
    h.1.choose_spec _ hw
  have hr : onPoints g.toRingHom (m:=F.D.μ) (n:=G.D.μ) h.2.choose (F.target t)=G.target u :=
    h.2.choose_spec z ⟨4,h₄,hz⟩
  have hu : (2:ℕ) • G.target u≠0 :=
    fourth (D.coverRay (direction (qray C j))) G.D h₄
  have hl := h.link hq hn
  exact hl.extend h.2.choose (hl.sign hp hr hu)

def AcrossMove (C : Cover L M (ZMod N)) (S : Rays ρ q A) (T : Rays ρ q D)
    (hn : ¬q∣N) (g : GI) (i j : Option (ZMod q)) : Prop :=
  ∃ h : Both C S T g i j,
    Edge.Transport (edge C S T hn i) (edge C S T hn j) g h.1.choose h.2.choose

open ReciprocalSums.EllipticCurves.TameLine in
theorem Orbit.across {χ : Quad ℚ} {σ : inertiaOver χ ρ} (h : Orbit C S T σ)
    (hq : 2<q) (hn : ¬q∣N) (l : Option (ZMod q)) :
    ∃ e : Fin (q+1) ≃ Option (ZMod q), e 0=l ∧
      (∀ i : Fin (q+1), AcrossMove C S T hn (σ^i.val).val.val l (e i)) ∧
      AcrossMove C S T hn (σ^(q+1)).val.val l l := by
  obtain ⟨e,he,ht,hb⟩ := h.2 l
  exact ⟨e,he,fun i => ⟨ht i,(ht i).transfer hq hn⟩,hb,hb.transfer hq hn⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
