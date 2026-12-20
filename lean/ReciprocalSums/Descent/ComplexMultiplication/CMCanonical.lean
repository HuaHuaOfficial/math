import ReciprocalSums.Descent.ComplexMultiplication.CMHead

/-! Recover the actual downward neighbours from the OLD marked N-table.
Use h=1 twice, on successive levels with the same orientation and lifted
unit, even when N is exactly divisible by 2. No arbitrary matching of
abstract cyclic groups, and no division-polynomial model of the old kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame
open Velu Tate
open scoped Classical nonZeroDivisors

variable {ι : AA →+* ℂ} {N n k h p q : ℕ} (T : Tables ι N)

/-- Full inverse image in the complex uniformizing line of the kernel of the
dual, intersected with the 2^h-torsion. -/
def primary (h : ℕ) : AddSubgroup ℂ :=
  T.src.lattice.toAddSubgroup.comap (N • AddMonoidHom.id ℂ) ⊓
  T.tgt.lattice.toAddSubgroup.comap ((2^h:ℕ) • AddMonoidHom.id ℂ)

def zed [NeZero n] (t : Plane n) : ℂ := (pick T.tgt n t:ℂ)/(n:ℂ)

theorem back_zero [NeZero n] (t : Plane n) :
    T.top.entry n (push (ret T.cover) n t)=0 ↔ N • zed T t ∈ T.src.lattice := by
  let c := ret T.cover (pick T.tgt n t)
  have hv : T.top.entry n (push (ret T.cover) n t) =
      T.top.D.table ι T.top.eq (Frame.divide T.src n c) :=
    (T.top.equal _ _).mpr (labelled _)
  rw [hv,T.top.D.zero]
  change (N • (pick T.tgt n t:ℂ))/(n:ℂ) ∈ T.src.lattice ↔
    N • ((pick T.tgt n t:ℂ)/(n:ℂ)) ∈ T.src.lattice
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_div_assoc]

theorem entry_iff [NeZero n] (t : Plane n) (h : ℕ) :
    (T.top.entry n (push (ret T.cover) n t)=0 ∧ (2^h:ℕ) • T.bot.entry n t=0) ↔
      zed T t ∈ primary T h := by
  rw [back_zero]
  change (_ ∧ (2^h:ℕ) • T.bot.D.table ι T.bot.eq
      (Frame.divide T.tgt n (pick T.tgt n t))=0) ↔ _
  rw [T.bot.D.order]
  rfl

/-- This reconstructs the lattice itself from the actual 2^h plane and its
arrow back to the OLD source. It is not a dimension/cardinality statement. -/
theorem decoded (h : ℕ) (z : ℂ) :
    z∈primary T h ↔ ∃ t : Plane (2^h),
      T.top.entry (2^h) (push (ret T.cover) (2^h) t)=0 ∧ z-zed T t ∈ T.tgt.lattice := by
  have inside {x : ℂ} (hx : x∈T.tgt.lattice) : x∈primary T h :=
    ⟨mult_period T.cover hx,T.tgt.lattice.toAddSubgroup.nsmul_mem hx _⟩
  constructor
  · intro hz
    let u : T.tgt.lattice := ⟨(2^h:ℕ) • z,hz.2⟩
    let t := label T.tgt (2^h) u
    have ha : (u:ℂ)/((2^h:ℕ):ℂ)-zed T t ∈ T.tgt.lattice :=
      (T.bot.D.residue ι T.bot.eq _ _).mp
        ((T.bot.equal u (pick T.tgt (2^h) t)).mpr (labelled _).symm)
    have he : (u:ℂ)/((2^h:ℕ):ℂ)=z := by
      change ((2^h:ℕ) • z)/((2^h:ℕ):ℂ)=z
      rw [nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]
    rw [he] at ha
    have hr : zed T t ∈ primary T h := by
      simpa only [sub_sub_cancel] using (primary T h).sub_mem hz (inside ha)
    exact ⟨t,(back_zero T t).mpr hr.1,ha⟩
  rintro ⟨t,ht,hz⟩
  have hr := (entry_iff T t h).mp ⟨ht,T.bot.torsion t⟩
  simpa only [sub_add_cancel] using (primary T h).add_mem (inside hz) hr

variable {A : Type} [CommRing A] {f : Form p N} (o : Oriented A f)
    (π : A →+* ZMod N)

/-- Stronger than equality of pair classes: no unrecorded scalar has been
inserted between the top, its old kernel, or the two Tates. -/
structure Marked (G : AddSubgroup A) (T : Tables ι N) : Prop where
  left : T.src.lattice.toAddSubgroup = Head.Image o (level π G)
  right : T.tgt.lattice.toAddSubgroup = Head.Image o G
  label : ∀ j, ∃ x∈G, π x=j ∧ o.i x=T.cover.rep j

theorem Marked.point {G : AddSubgroup A} (B : Marked o π G T) :
    T.point = CM.point π o G := by
  unfold Tables.point
  rw [B.left,B.right]
  rfl

def Ready (G : AddSubgroup A) :=
  covered π G ∧ Lambda.Atlas (Head.Image o (level π G)) ∧ Lambda.Atlas (Head.Image o G)

theorem table_exists (G : AddSubgroup A) (g : Ready o π G) (ι : AA →+* ℂ) :
    ∃ T : Tables ι N, Marked o π G T := by
  obtain ⟨hc,⟨L,hL,gl⟩,⟨M,hM,gm⟩⟩ := g
  obtain ⟨F⟩ := realize ι (WP.standard L) (gl (WP.standard L))
  obtain ⟨B⟩ := realize ι (WP.standard M) (gm (WP.standard M))
  obtain ⟨C,hC⟩ := of_level o π G hc hL hM
  exact ⟨⟨L,M,F,B,C⟩,AddSubgroup.ext hL,AddSubgroup.ext hM,hC⟩

/-- Choosing once as a function of the embedded subgroup makes common
prefixes literally the same algebraic frame and marked quotient table. -/
def realizeOnce (ι : AA →+* ℂ) (G : AddSubgroup A) (g : Ready o π G) : Tables ι N :=
  (table_exists o π G g ι).choose

theorem same (ι : AA →+* ℂ) {G H : AddSubgroup A} (g : Ready o π G)
    (h : Ready o π H) (he : G=H) :
    realizeOnce o π ι G g = realizeOnce o π ι H h := by subst H;rfl

variable [NeZero N] [IsDedekindDomain A] [Fintype (ClassGroup A)] {π}
    (S : DyadicAt p π) {I : Ideal A} {u : ℤ_[2]}

theorem identify (hd : 2∣N) (hi : Clean I 2) (hu : IsUnit u)
    (hh : 2^h∣N) (k : ℕ) (B : Marked o π (H o S.e I (k+h) u) T) :
    primary T h = Lat o S.e I u k := by
  obtain ⟨Q,hq⟩ := hh
  apply AddSubgroup.ext
  intro z
  unfold primary
  rw [B.left,B.right]
  change (N • z∈Head.Image o (level π (H o S.e I (k+h) u)) ∧
    (2^h:ℕ) • z∈Lat o S.e I u (k+h)) ↔ _
  rw [nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact Head.period_iff o S hq hd hi hu k z

/-- The old-level dual, not a postulated choice, detects the lower torus
on every torsion table in the fixed algebraic closure. -/
theorem entry_lower (hd : 2∣N) (hi : Clean I 2) (hu : IsUnit u)
    (hh : 2^h∣N) (k : ℕ) (B : Marked o π (H o S.e I (k+h) u) T)
    [NeZero n] (t : Plane n) :
    (T.top.entry n (push (ret T.cover) n t)=0 ∧ (2^h:ℕ) • T.bot.entry n t=0) ↔
      zed T t ∈ Lat o S.e I u k := by
  rw [entry_iff,identify T o S hd hi hu hh k B]

def read (Y : Tables ι N) : ℂ :=
  (Delta T.tgt.lattice.toAddSubgroup * (((2:ℂ)^0)⁻¹)^12)^2 *
    (Delta (primary Y 1) * (((2:ℂ)^2)⁻¹)^12) /
    (Delta (primary T 1) * (((2:ℂ)^1)⁻¹)^12)^3

/-- Two successive arrows at the *same* old N, not an illicit assumption
that 4 divides N. All three Δ's are the lattices used by etaF. -/
theorem read_eq (hd : 2∣N) (hi : Clean I 2) (t : U n) (Y : Tables ι N)
    (B : Marked o π (descendant o S.e I t (n+2)) T)
    (B' : Marked o π (descendant o S.e I t (n+1)) Y) :
    primary T 1=Y.tgt.lattice.toAddSubgroup ∧ read T Y = etaF o S.e I t := by
  have h1 : 2^1∣N := by simpa only [pow_one] using hd
  have hf := identify T o S hd hi (lift t).isUnit h1 (n+1) B
  have hg := identify Y o S hd hi (lift t).isUnit h1 n B'
  constructor
  · rw [B'.right,hf];rfl
  unfold read
  rw [B.right,hf,hg]
  rfl

variable [Fact p.Prime] [Ring.HasFiniteQuotients A]
   [CharZero A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem ready (hm : p%8=7) (hd : 2∣N) (J : (Ideal A)⁰) (hi : Clean J.val N)
    (u : ℤ_[2]ˣ) (k : ℕ) : Ready o π (H o S.e J.val k u) := by
  refine ⟨?_,?_,Lambda.vertical o S.e J u S hm k⟩
  · obtain ⟨F⟩ := fibre_exists o S.e hd k
    have hc := F.cover π hd hi (Dyadic.redU (k+2) u)
    rw [← linked o S.e F J.val u] at hc
    intro v
    obtain ⟨x,hx,he⟩ := hc v
    exact ⟨x,⟨hx.1,dvd_trans (pow_dvd_pow _ (Nat.le_add_right k 2)) hx.2⟩,he⟩
  let W : (Ideal A)⁰ := ⟨J.val ⊓ RingHom.ker π,mem_nonZeroDivisors_of_ne_zero (by
    have hx : (N:A)*(Ideal.absNorm J.val:A) ∈ (J.val ⊓ RingHom.ker π : Ideal A) :=
      ⟨J.val.mul_mem_left _ (Ideal.absNorm_mem J.val),by simp⟩
    intro he
    rw [he] at hx
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
      (Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne') hx)⟩
  have hl : level π (H o S.e J.val k u) = H o S.e W.val k u := by
    apply AddSubgroup.ext
    intro z
    exact ⟨fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩,fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩⟩
  rw [hl]
  exact Lambda.vertical o S.e W u S hm k

open ReciprocalSums.QuadraticOrders
variable {o}
theorem actual (hp : p%8=7) (hd : 2∣N)
    (D : Fibre S.e o n) (B₀ : Reps A N q) (ι : AA →+* ℂ) :
    ∃ T : Disk A n → ℕ → Tables ι N,
      (∀ (j : Disk A n) k, Marked o π (descendant o S.e (B₀.rep j.1).val j.2 k) (T j k)) ∧
      (∀ j, (T j (n+2)).point=D.genuine π B₀ j ∧
        primary (T j (n+2)) 1=(T j (n+1)).tgt.lattice.toAddSubgroup ∧
        read (T j (n+2)) (T j (n+1))=etaF o S.e (B₀.rep j.1).val j.2) ∧
      (∀ (j : Disk A n) k, k≤n+1 → T (j.1,flip n*j.2) k=T j k) ∧
      (∀ (k b : ℕ) [NeZero b], ∃ b₁ b₂ : ℕ,
        Protected (fun j => (T j k).top) b b₁ ∧ Protected (fun j => (T j k).bot) b b₂) := by
  let τ (j : Disk A n) (k : ℕ) := realizeOnce o π ι
    (descendant o S.e (B₀.rep j.1).val j.2 k)
    (ready o S hp hd _ (B₀.hN j.1) (lift j.2) k)
  have ht (j : Disk A n) (k : ℕ) :
      Marked o π (descendant o S.e (B₀.rep j.1).val j.2 k) (τ j k) :=
    (table_exists o π _ (ready o S hp hd _ (B₀.hN j.1) (lift j.2) k) ι).choose_spec
  refine ⟨τ,ht,?_,?_,?_⟩
  · intro j
    refine ⟨?_,read_eq _ o S hd ((B₀.hN j.1).smaller hd) j.2 _ (ht j _) (ht j _)⟩
    rw [Marked.point _ o π (ht j (n+2)),descendant_top o S.e _ D]
    rfl
  · intro j k hk
    apply same
    exact projected o S.e _ _ hk
  intro k b _
  obtain ⟨b₁,h₁⟩ := protect (fun j => (τ j k).top) b
  obtain ⟨b₂,h₂⟩ := protect (fun j => (τ j k).bot) b
  exact ⟨b₁,b₂,h₁,h₂⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
