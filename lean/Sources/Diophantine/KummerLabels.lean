import DotsKummerEdge

/-! Red38. All n-torsion in the same marked analytic table, not merely
the points we happened to quotient by. The transport is a true additive
permutation over each requested n. The same n on both sides is retained
even if it is a multiple of q, N, or both. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace DotsCM.Analytic.Frame
open DotsCurve DotsCurve.Center.Receiver G5.AstraFrob AstraSelmer WeierstrassCurve
open scoped Classical
variable {ι : AA →+* ℂ} {L M : PeriodPair} {a b d e : ℂ}
  (A : Frame ι L a b)

/-- A marked half-period realizes its ordinate with the given analytic
sign. The proof does not presume that a quadratic root was chosen twice. -/
private theorem hit_x {x y : AA} (h : (E A.μ).Nonsingular x y)
    {z : ℂ} (hz : z∉L.lattice) (h₂ : z+z∈L.lattice)
    (he : ι x=WP.x L a b z) :
    ∃ t : grid L, A.D.table ι A.eq t = .some x y h := by
  let s : grid L := ⟨z,2,by decide,by rw [two_smul]; exact h₂⟩
  have hf : A.D.table ι A.eq s≠0 := fun ha => hz ((A.D.zero ι A.eq s).mp ha)
  have hg : (A.D.table ι A.eq s).xRep 0=x :=
    ι.injective ((A.D.abscissa ι A.eq s hz).trans he.symm)
  have hp : A.D.table ι A.eq s = .some x y h ∨ A.D.table ι A.eq s= -(.some x y h : Points A.μ) := by
    cases h' : A.D.table ι A.eq s with
    | zero => exact (hf h').elim
    | some x' y' hxy =>
      rw [h'] at hg
      exact (Affine.Point.X_eq_iff (h₁:=hxy) (h₂:=h)).mp hg
  rcases hp with hr|hr
  · exact ⟨s,hr⟩
  · exact ⟨-s,by rw [map_neg,hr,neg_neg]⟩

theorem hit_two (P : Points A.μ) (hp : (2:ℕ) • P=0) :
    ∃ t : grid L, A.D.table ι A.eq t=P := by
  cases P with
  | zero => exact ⟨0,map_zero (A.D.table ι A.eq)⟩
  | some x y h =>
    rw [two_smul] at hp
    have hu := eq_neg_of_add_eq_zero_left hp
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] at hu
    have hzero : y=0 := by
      have hh : (2:AA)*y=0 := by
        rw [two_mul]
        exact (congrArg (fun v => y+v) hu.2).trans (add_neg_cancel y)
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    have hx := (smooth A.nz A.no).mp h
    rw [hzero,zero_pow (by decide : 2≠0)] at hx
    rcases mul_eq_zero.mp hx.symm with hk|hk
    · rcases mul_eq_zero.mp hk with hf|hf
      · exact A.hit_x h A.D.ha A.D.ta (by rw [hf,map_zero,WP.x,sub_self,zero_div])
      · exact A.hit_x h A.D.hb A.D.tb (by
          rw [sub_eq_zero.mp hf,map_one,WP.x,div_self (sub_ne_zero.mpr A.D.hd)])
    · refine A.hit_x h A.D.third.1 ?_ ?_
      · convert L.lattice.add_mem A.D.ta A.D.tb using 1
        abel
      · rw [sub_eq_zero.mp hk,A.eq,A.D.third_value]

private theorem grid_div (t : grid L) (p : ℕ) (hp : 0<p) :
    ∃ w : grid L, p • w=t := by
  have he : p • ((t:ℂ)/p)=(t:ℂ) := by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  obtain ⟨n,hn,ht⟩ := t.property
  exact ⟨⟨(t:ℂ)/p,n*p,Nat.mul_pos hn hp,by rw [mul_smul,he];exact ht⟩,Subtype.ext he⟩

theorem hit {n : ℕ} (hn : 0<n) (P : Points A.μ) (ht : n • P=0) :
    ∃ t : grid L, A.D.table ι A.eq t=P := by
  revert hn P
  induction n using induction_on_primes with
  | zero => intro h; exact (Nat.lt_irrefl 0 h).elim
  | one =>
    intro _ X hx
    rw [one_smul] at hx
    exact ⟨0,(map_zero (A.D.table ι A.eq)).trans hx.symm⟩
  | prime_mul p m hp ih =>
    intro hn P ht
    have hm : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hn;omega)
    rw [mul_comm p m,mul_smul] at ht
    obtain ⟨t,he⟩ := ih hm (p • P) ht
    obtain ⟨w,hw⟩ := grid_div t p hp.pos
    have hr : p • (P-A.D.table ι A.eq w)=0 := by
      rw [smul_sub,←map_nsmul,hw,he,sub_self]
    have hk : ∃ u : grid L, A.D.table ι A.eq u=P-A.D.table ι A.eq w := by
      rcases hp.two_le.eq_or_lt with h₂|h₂
      · subst p
        exact A.hit_two _ hr
      · letI : Fact p.Prime := ⟨hp⟩
        obtain ⟨v,hv⟩ := A.complete h₂ _ hr
        exact ⟨divide L p (pick L p v),hv⟩
    obtain ⟨u,hu⟩ := hk
    exact ⟨u+w,by rw [map_add,hu,sub_add_cancel]⟩

theorem full_entry (n : ℕ) [NeZero n] (P : Points A.μ) (ht : n • P=0) :
    ∃! v : Plane n, A.entry n v=P := by
  obtain ⟨t,he⟩ := A.hit (NeZero.pos n) P ht
  obtain ⟨v,hv⟩ := A.enumerate (n:=n) t ((A.D.order ι A.eq t n).mp (by rw [he,ht]))
  exact ⟨v,hv.trans he,fun w hw => A.independent n (hw.trans (hv.trans he).symm)⟩

variable (B : Frame ι M d e) (g : GI) (h : g A.μ=B.μ) (n : ℕ) [NeZero n]

private theorem universal_map :
    ∃ σ : Plane n ≃+ Plane n, ∀ v, onPoints g.toRingHom (m:=A.μ) (n:=B.μ) h
      (A.entry n v)=B.entry n (σ v) := by
  let F := pointHom g.toRingHom (m:=A.μ) (n:=B.μ) h
  choose f hf using fun v : Plane n =>
    (B.full_entry n (F (A.entry n v)) (by rw [←map_nsmul,A.torsion,map_zero])).exists
  have hi : Function.Injective f := by
    intro u v he
    apply A.independent n
    apply onPoints_injective g.toRingHom (m:=A.μ) (n:=B.μ) h
    exact (hf u).symm.trans ((congrArg (B.entry n) he).trans (hf v))
  have hb : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩
  have ha (u v : Plane n) : f (u+v)=f u+f v := by
    apply B.independent n
    rw [hf,map_add,map_add,map_add,hf,hf]
  let J : Plane n →+ Plane n := {
    toFun := f
    map_zero' := by
      change f 0=0
      apply B.independent n
      rw [hf,map_zero,map_zero,map_zero]
    map_add' := ha
  }
  exact ⟨AddEquiv.ofBijective J hb,fun v => (hf v).symm⟩

/-- The entire n-plane, not just an individual point, with the fixed
choice of signed frames at its two ends. -/
def relabel : Plane n ≃+ Plane n :=
  (A.universal_map B g h n).choose

theorem relabel_entry (v : Plane n) :
    onPoints g.toRingHom (m:=A.μ) (n:=B.μ) h (A.entry n v)=
      B.entry n (A.relabel B g h n v) :=
  (A.universal_map B g h n).choose_spec v

/-- Coherence even across unrelated levels, without asserting the
natural-number representatives themselves are unchanged. -/
theorem relabel_coherent {m : ℕ} [NeZero m] (u : Plane n) (v : Plane m) :
    B.entry n (A.relabel B g h n u)=B.entry m (A.relabel B g h m v) ↔
      A.entry n u=A.entry m v := by
  rw [←relabel_entry,←relabel_entry]
  exact (onPoints_injective g.toRingHom (m:=A.μ) (n:=B.μ) h).eq_iff

end DotsCM.Analytic.Frame

namespace DotsCurve.Center.Receiver.CM.Velu.Edge
open DotsCM.Analytic DotsCM.Analytic.Frame G5.AstraFrob AstraSelmer
open scoped Classical
variable {ι : AA →+* ℂ} {N : ℕ} [NeZero N] {F G : Edge ι N}
  {g : GI} {ha : g F.A.μ=G.A.μ} {hd : g F.D.μ=G.D.μ}

/-- The target is *forced* at the original n, including the kernel case.
The two separately defined additive permutations must commute with the
actual degree-N map. There is no primeness or coprimality assumption here. -/
theorem Transport.diagram (h : Transport F G g ha hd) (n : ℕ) [NeZero n] (v : Plane n) :
    F.D.relabel G.D g hd n (push (inc F.C) n v) =
      push (inc G.C) n (F.A.relabel G.A g ha n v) := by
  apply G.D.independent n
  rw [←relabel_entry,push_entry,push_entry]
  exact (h.total (divide F.L n (pick F.L n v))
    (divide G.L n (pick G.L n (F.A.relabel G.A g ha n v)))
    (F.A.relabel_entry G.A g ha n v)).2.2

theorem Transport.ray (h : Transport F G g ha hd) (j : ZMod N) :
    F.A.relabel G.A g ha N (Velu.ray F.C j)=Velu.ray G.C j := by
  apply G.A.independent N
  rw [←relabel_entry,ray_entry,ray_entry]
  exact h.kernel j

theorem Transport.lift (h : Transport F G g ha hd) (n : ℕ) [NeZero n]
    (t : grid F.L) (ht : n • F.source t=0) :
    ∃ u : grid G.L, n • G.source u=0 ∧
      onPoints g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha (F.source t)=G.source u ∧
      g (F.sx t)=G.sx u ∧ g (F.sy t)=G.sy u ∧
      onPoints g.toRingHom (m:=F.D.μ) (n:=G.D.μ) hd (F.target t)=G.target u := by
  obtain ⟨v,hv,_⟩ := F.A.full_entry n (F.source t) ht
  let w := F.A.relabel G.A g ha n v
  let u := divide G.L n (pick G.L n w)
  have hu : onPoints g.toRingHom (m:=F.A.μ) (n:=G.A.μ) ha (F.source t)=G.source u := by
    rw [←hv]
    exact F.A.relabel_entry G.A g ha n v
  exact ⟨u,G.A.torsion w,hu,h.total t u hu⟩

end DotsCurve.Center.Receiver.CM.Velu.Edge
#print axioms DotsCM.Analytic.Frame.hit_two
#print axioms DotsCM.Analytic.Frame.hit
#print axioms DotsCM.Analytic.Frame.full_entry
#print axioms DotsCM.Analytic.Frame.relabel_entry
#print axioms DotsCM.Analytic.Frame.relabel_coherent
#print axioms DotsCurve.Center.Receiver.CM.Velu.Edge.Transport.diagram
#print axioms DotsCurve.Center.Receiver.CM.Velu.Edge.Transport.ray
#print axioms DotsCurve.Center.Receiver.CM.Velu.Edge.Transport.lift
