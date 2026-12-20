import ReciprocalSums.Descent.ComplexMultiplication.CMDelta

/-! Read the old discriminant detector on the SAME marked tables
over Qbar. The actual dual kernel is queried at level two; this step is
used twice with its original orientation, including if 2 exactly divides N.
No basis of a higher two-power level and no analytic branch of a root. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame
open Velu Tate
open scoped Classical nonZeroDivisors

variable {ι : AA →+* ℂ} {N n k p q : ℕ} (T : Tables ι N)

def Active (t : Plane 2) :=
  T.top.entry 2 (push (ret T.cover) 2 t) = 0 ∧ t ≠ 0

def ab (t : Plane 2) : AA := (T.bot.entry 2 t).xRep 0

def factor : AA :=
  if h : ∃ t, Active T t then WD.kappa (ab T h.choose) T.bot.μ else 0

def value (Y : Tables ι N) : AA := 2^12 * factor Y / (factor T)^2

theorem zed_eq (t r : Plane 2) : zed T t - zed T r ∈ T.tgt.lattice ↔ t = r := by
  rw [← (T.bot.independent 2).eq_iff]
  exact (T.bot.D.residue ι T.bot.eq (Frame.divide T.tgt 2 (pick T.tgt 2 t))
    (Frame.divide T.tgt 2 (pick T.tgt 2 r))).symm

theorem zed_zero (t : Plane 2) : zed T t ∈ T.tgt.lattice ↔ t = 0 := by
  rw [← (T.bot.independent 2).eq_iff,map_zero]
  exact (T.bot.D.zero ι T.bot.eq (Frame.divide T.tgt 2 (pick T.tgt 2 t))).symm

theorem on_point (t : Plane 2) (ht : t≠0) :
    ι (ab T t)=WP.x T.tgt (T.tgt.ω₁/2) (T.tgt.ω₂/2) (zed T t) :=
  T.bot.D.abscissa ι T.bot.eq (Frame.divide T.tgt 2 (pick T.tgt 2 t))
    ((zed_zero T t).not.mpr ht)

theorem active_iff (t : Plane 2) :
    Active T t ↔ zed T t∈primary T 1 ∧ zed T t∉T.tgt.lattice := by
  rw [decoded,zed_zero]
  constructor
  · exact fun h => ⟨⟨t,h.1,by simp⟩,h.2⟩
  · rintro ⟨⟨r,hr,he⟩,hn⟩
    have eq := (zed_eq T t r).mp he
    exact ⟨eq.symm ▸ hr,hn⟩

theorem map_kappa {F K : Type*} [Field F] [Field K] (ρ : F →+* K) (x y : F) :
    ρ (WD.kappa x y) = WD.kappa (ρ x) (ρ y) := by
  simp [WD.kappa,WD.A,WD.B,map_ofNat]

variable {R : Type} [CommRing R] {f : Form p N} (o : Oriented R f)
    {π : R →+* ZMod N} [NeZero N] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : DyadicAt p π) [Fact p.Prime] [Ring.HasFiniteQuotients R]

omit [NeZero N] in
theorem off_axis (hd : 2∣N) (J : (Ideal R)⁰) (hi : Clean J.val 2)
    (u : ℤ_[2]ˣ) (k : ℕ) :
    ∃ z ∈ Lat o S.e J.val u k, z∉Lat o S.e J.val u (k+1) := by
  obtain ⟨c,y,_,_,h⟩ := coordinates o J
  have hY := diff_Y o S.e hd hi h u.isUnit
  have hy : y ∈ J.val := (h _).mpr ⟨0,1,by simp⟩
  have ht := at_line o S.e J.val u hy hY k
  refine ⟨o.i (line y k 1),⟨_,(ht 0 1).mpr (by rw [pow_zero];exact Subsingleton.elim _ _),rfl⟩,?_⟩
  rintro ⟨a,ha,he⟩
  have hh := (ht 1 1).mp (o.inj he ▸ ha)
  norm_num at hh

theorem only_one (hd : 2∣N) (J : (Ideal R)⁰) (hi : Clean J.val 2)
    (u : ℤ_[2]ˣ) (k : ℕ) (H : Marked o π (Tate.H o S.e J.val (k+1) u) T) :
    ∃! t, Active T t := by
  have hg : T.tgt.lattice.toAddSubgroup = Lat o S.e J.val u (k+1) := H.right
  have hw := identify T o S hd hi u.isUnit (by simpa using hd : 2^1∣N) k H
  obtain ⟨z,hz,hn⟩ := off_axis o S hd J hi u k
  rw [←hw,decoded] at hz
  obtain ⟨t,hq,hy⟩ := hz
  have ht : Active T t := by
    refine ⟨hq,fun he => hn ?_⟩
    rw [←hg]
    change z∈T.tgt.lattice
    simpa only [sub_add_cancel] using T.tgt.lattice.add_mem hy ((zed_zero T t).mpr he)
  have hh := (active_iff T t).mp ht
  change _ ∧ zed T t∉T.tgt.lattice.toAddSubgroup at hh
  rw [hg,hw] at hh
  have cc := (Lambda.next_coset o S.e (u:ℤ_[2]) hh.1 hh.2).2
  refine ⟨t,ht,fun r hr => ?_⟩
  change Active T r at hr
  rw [active_iff] at hr
  change _ ∧ zed T r∉T.tgt.lattice.toAddSubgroup at hr
  rw [hg,hw] at hr
  apply (zed_eq T r t).mp
  change _ ∈ T.tgt.lattice.toAddSubgroup
  rw [hg]
  exact ((cc _).mp hr.1).resolve_left hr.2

theorem single (hd : 2∣N) (J : (Ideal R)⁰) (hi : Clean J.val 2)
    (u : ℤ_[2]ˣ) (k : ℕ) (H : Marked o π (Tate.H o S.e J.val (k+1) u) T) :
    ι (factor T) = D o S.e J.val k u / D o S.e J.val (k+1) u ∧
    ∀ t, Active T t → WD.B (ab T t) T.bot.μ ≠ 0 ∧
      factor T = WD.kappa (ab T t) T.bot.μ := by
  have hg : T.tgt.lattice.toAddSubgroup = Lat o S.e J.val u (k+1) := H.right
  have hw := identify T o S hd hi u.isUnit (by simpa using hd : 2^1∣N) k H
  have ht := only_one T o S hd J hi u k H
  obtain ⟨M,hM⟩ := Lambda.period_level o S.e J u k
  have eM : M.lattice.toAddSubgroup = Lat o S.e J.val u k := AddSubgroup.ext hM
  obtain ⟨t,h,uniq⟩ := ht
  have hp := (active_iff T t).mp h
  have hn := hp.2
  change _ ∧ zed T t∉T.tgt.lattice.toAddSubgroup at hp
  rw [hg,hw] at hp
  obtain ⟨d,cd⟩ := Lambda.next_coset o S.e (u:ℤ_[2]) hp.1 hp.2
  have cv : WP.Cover T.tgt M 1 (zed T t) := by
    refine ⟨one_ne_zero,hn,?_,?_⟩
    · change _∈T.tgt.lattice.toAddSubgroup
      rw [hg];exact d
    intro w
    rw [one_mul,hM]
    change _ ↔ w∈T.tgt.lattice.toAddSubgroup ∨ w-zed T t∈T.tgt.lattice.toAddSubgroup
    rw [hg];exact cd w
  have hL : Delta T.tgt.lattice.toAddSubgroup≠0 := by
    rw [hg];exact Tate.ne o S.e hd J hi u.isUnit _
  have hU : Delta M.lattice.toAddSubgroup≠0 := by
    rw [eM];exact Tate.ne o S.e hd J hi u.isUnit _
  obtain ⟨hb,he⟩ := WD.transfer cv (WP.standard T.tgt) hL hU
  have hfac : factor T = WD.kappa (ab T t) T.bot.μ := by
    have hex : ∃ t, Active T t := ⟨t,h⟩
    rw [factor,dite_eq_left hex,uniq hex.choose hex.choose_spec]
  constructor
  · rw [hfac,map_kappa,on_point T t h.2,T.bot.eq,←he,hg,eM];rfl
  · intro r hr
    rw [uniq r hr]
    refine ⟨fun hz => hb ?_,hfac⟩
    simpa [WD.B,map_ofNat,on_point T t h.2,T.bot.eq] using congrArg ι hz

/-- A single fixed algebraic detector. Its two presentations give the
normalization and the actual reflected signed quotient, respectively. -/
theorem repeated (hd : 2∣N) (J : (Ideal R)⁰) (hi : Clean J.val 2) (u : U n)
    (Y T' : Tables ι N)
    (H : Marked o π (descendant o S.e J.val u (n+2)) T)
    (HY : Marked o π (descendant o S.e J.val u (n+1)) Y)
    (H' : Marked o π (descendant o S.e J.val (flip n*u) (n+2)) T') :
    ι (value T Y) = etaF o S.e J.val u ∧
    value T Y = -(factor T') / factor T ∧
    ι (value T Y) = read T Y := by
  have hb (r : U n) (k : ℕ) : deltaF o S.e J.val r k ≠ 0 :=
    Tate.ne o S.e hd J hi (lift r).isUnit k
  have h1 : ι (factor T) = deltaF o S.e J.val u (n+1) / deltaF o S.e J.val u (n+2) :=
    (single T o S hd J hi (lift u) (n+1) H).1
  have h2 : ι (factor Y) = deltaF o S.e J.val u n / deltaF o S.e J.val u (n+1) :=
    (single Y o S hd J hi (lift u) n HY).1
  have h3 : ι (factor T') = deltaF o S.e J.val u (n+1) / deltaF o S.e J.val (flip n*u) (n+2) := by
    have he : deltaF o S.e J.val (flip n*u) (n+1) = deltaF o S.e J.val u (n+1) := by
      unfold deltaF;rw [projected o S.e J.val u le_rfl]
    rw [←he]
    exact (single T' o S hd J hi (lift (flip n*u)) (n+1) H').1
  have hq : ι (value T Y) = etaF o S.e J.val u := by
    rw [value,map_div₀,map_mul,map_pow,map_pow,map_ofNat,h1,h2]
    change _ = (deltaF o S.e J.val u (n+2)*(((2:ℂ)^0)⁻¹)^12)^2 *
      (deltaF o S.e J.val u n*(((2:ℂ)^2)⁻¹)^12) /
      (deltaF o S.e J.val u (n+1)*(((2:ℂ)^1)⁻¹)^12)^3
    have ha := hb u n
    have hd1 := hb u (n+1)
    have hd2 := hb u (n+2)
    field_simp
  refine ⟨hq,?_,hq.trans (read_eq T o S hd hi u Y H HY).2.symm⟩
  apply ι.injective
  rw [hq,ratio_finite o S.e hd J hi,map_div₀,map_neg,h1,h3]
  have hn := hb u (n+1)
  have he := hb u (n+2)
  have hf := hb (flip n*u) (n+2)
  field_simp

open ReciprocalSums.QuadraticOrders
variable [CharZero R] [Algebra.IsQuadraticExtension ℤ R] [Module.Finite ℤ R] {o}

theorem old_detector (hp : p%8=7) (hd : 2∣N)
    (D : Fibre S.e o n) (B₀ : Reps R N q) (ι : AA →+* ℂ) :
    ∃ T : Disk R n → ℕ → Tables ι N,
      (∀ (j : Disk R n) k, Marked o π (descendant o S.e (B₀.rep j.1).val j.2 k) (T j k)) ∧
      (∀ (j : Disk R n) k, ∃! t, Active (T j (k+1)) t) ∧
      (∀ j, (T j (n+2)).point=D.genuine π B₀ j ∧
        ι (value (T j (n+2)) (T j (n+1)))=etaF o S.e (B₀.rep j.1).val j.2 ∧
        value (T j (n+2)) (T j (n+1))=
          -(factor (T (j.1,flip n*j.2) (n+2))) / factor (T j (n+2)) ∧
        ι (value (T j (n+2)) (T j (n+1)))=read (T j (n+2)) (T j (n+1))) ∧
      (∀ (j : Disk R n) k, k≤n+1 → T (j.1,flip n*j.2) k=T j k) ∧
      (∀ (k b : ℕ) [NeZero b], ∃ b₁ b₂ : ℕ,
        Protected (fun j => (T j k).top) b b₁ ∧ Protected (fun j => (T j k).bot) b b₂) := by
  obtain ⟨τ,hT,hpnt,hpre,hpro⟩ := actual S hp hd D B₀ ι
  refine ⟨τ,hT,?_,?_,hpre,hpro⟩
  · intro j k
    exact only_one (τ j (k+1)) o S hd (B₀.rep j.1) ((B₀.hN j.1).smaller hd) (lift j.2) k (hT j _)
  intro j
  refine ⟨(hpnt j).1,?_⟩
  exact repeated _ o S hd (B₀.rep j.1) ((B₀.hN j.1).smaller hd) j.2 _ _
    (hT j _) (hT j _) (hT (j.1,flip n*j.2) _)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
