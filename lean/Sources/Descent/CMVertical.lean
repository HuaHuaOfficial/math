import ReceiverCMHorizontal
import ReceiverLowering
import ReceiverDescent

/-! The actual degree N pair in the dyadic disk, including the bad prime 2.
One does not need the level kernel ideal to be 2-clean: at each step there
is at most one nonzero coset.  Hence both endpoints inherit algebraicity
from their respective horizontal ideal, with every choice of full level 2. -/
noncomputable section
namespace DotsCurve.Center.Receiver.WP
open PeriodPair
open scoped Classical

variable {L M : PeriodPair} {a b c d : ℂ}

def Good (L : PeriodPair) := ∀ ⦃a b⦄, Mark L a b → IsIntegral ℚ (lam L a b)

theorem Mark.half (h : Mark L a b) (he : IsIntegral ℚ (lam L a b))
    {z : ℂ} (hz : z ∉ L.lattice) (h₂ : z+z ∈ L.lattice) :
    IsIntegral ℚ (x L a b z) := by
  have eq := (cubic_x L h.na h.ta h.nb h.tb h.ba hz).symm
  rw [zero_two L h₂,zero_div,zero_pow (by decide : 2≠0)] at eq
  have e := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr h.ba)
  rw [mul_eq_zero,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero] at e
  rcases e with (((h'|h')|h')|h')
  · norm_num at h'
  · rw [h']; exact isIntegral_zero
  · rw [h']; exact isIntegral_one
  · rwa [h']

theorem Mark.good (h : Mark L a b) (he : IsIntegral ℚ (lam L a b)) : Good L := by
  intro j k mk
  have hh : lam L j k =
      (x L a b (j+k)-x L a b j)/(x L a b k-x L a b j) := by
    rw [mk.lam_x,x,x,x,x,←sub_div,←sub_div,
      sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr h.ba)]
  have hj := h.half he mk.na mk.ta
  rw [hh,div_eq_mul_inv]
  exact ((h.half he mk.nc mk.tc).sub hj).mul (((h.half he mk.nb mk.tb).sub hj).inv)

theorem Good.of_equal (h : Good M) (hm : ∀ t : ℂ, t∈L.lattice ↔ t∈M.lattice) :
    Good L := by
  intro a b m
  have h' : Mark M a b := ⟨(hm _).not.mp m.na,(hm _).mp m.ta,
    (hm _).not.mp m.nb,(hm _).mp m.tb,(hm _).not.mp m.sep⟩
  have hx : lam L a b = lam M a b := by
    simpa only [one_mul] using similar_lam (L:=M) (M:=L) (c:=1) one_ne_zero
      (fun t => by rw [one_mul];exact hm t) h' (by simpa only [one_mul] using m)
  rw [hx]
  exact h h'

theorem standard (L : PeriodPair) : Mark L (L.ω₁/2) (L.ω₂/2) := by
  refine ⟨L.ω₁_div_two_notMem_lattice,by rw [add_halves];exact L.ω₁_mem_lattice,
    L.ω₂_div_two_notMem_lattice,by rw [add_halves];exact L.ω₂_mem_lattice,?_⟩
  have hh := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α:= -1/2) (β:=1/2)).not.mpr (by norm_num)
  convert hh using 2
  push_cast;ring

theorem extend (ha : a ∉ L.lattice) (ht : a+a ∈ L.lattice) : ∃ b, Mark L a b := by
  have m := standard L
  by_cases h : L.ω₁/2-a ∈ L.lattice
  · refine ⟨L.ω₂/2,ha,ht,m.nb,m.tb,fun he => m.sep ?_⟩
    simpa only [sub_sub_sub_cancel_right] using sub_mem he h
  · exact ⟨L.ω₁/2,ha,ht,m.na,m.ta,h⟩

theorem Cover.back (h : Cover L M c a) (hm : Good M) : Good L := by
  obtain ⟨b,m⟩ := extend h.na h.ta
  have nb : c*b ∉ M.lattice := by
    rw [h.pre]
    exact not_or.mpr ⟨m.nb,m.sep⟩
  obtain ⟨d,m'⟩ := extend nb (by rw [←mul_add,h.pre];exact Or.inl m.tb)
  have mt : Mark M d (c*b) := ⟨m'.nb,m'.tb,m'.na,m'.ta,
      fun hh => m'.sep (by simpa only [neg_sub] using neg_mem hh)⟩
  apply m.good
  let u := lam L a b
  let v := lam M d (c*b)
  let t := 1+8*(1-v)/v^2
  have hv : IsIntegral ℚ v := hm mt
  have h1 : IsIntegral ℚ (1:ℂ) := isIntegral_one
  have hi : IsIntegral ℚ t := by
    unfold t
    rw [div_eq_mul_inv]
    exact h1.add (((isIntegral_natCast 8).mul (h1.sub hv)).mul (hv.pow 2).inv)
  have hq : (1-u)^2=16*u*(1-v)/v^2 :=
    (eq_div_iff (pow_ne_zero 2 mt.nz)).mpr ((mul_comm _ _).trans (h.step m mt))
  have ht : IsIntegral ℚ ((u-t)^2) := by
    have he : (u-t)^2=t^2-1+((1-u)^2-16*u*(1-v)/v^2) := by unfold t;ring
    rw [he,hq,sub_self,add_zero]
    exact (hi.pow 2).sub h1
  simpa only [sub_add_cancel] using (IsIntegral.of_pow (by decide : 0<2) ht).add hi

end DotsCurve.Center.Receiver.WP
 
namespace DotsCurve.Center.Receiver.CM.Lambda
open scoped Classical nonZeroDivisors
open UpperHalfPlane Tate

variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N} (o : Oriented A f)

/- The horizontal and vertical indices of the actual additive subgroup.
This is needed on the source: ker π_N is NOT 2-clean when 2 divides N. -/
theorem int_mem {T : AddSubgroup A} {x : A} (h : x∈T) (b : ℤ) :
    (b:A)*x ∈ T := by rw [← zsmul_eq_mul]; exact T.zsmul_mem h b

theorem basis {T : AddSubgroup A} {n : ℤ} (hn : 0<n)
    (hn₁ : (n:A)∈T) (hn₂ : (n:A)*o.root∈T) :
    ∃ a b c : ℤ, 0 < b ∧ 0 < c ∧ ∀ y : A, y ∈ T ↔
        ∃ r s : ℤ, y = r*((a:A)+b*o.root)+s*c := by
  let U : Ideal ℤ := {
    carrier := {a | (a:A)∈T}
    zero_mem' := by simp
    add_mem' := by intro a b ha hb;change ((a+b:ℤ):A)∈T;rw [Int.cast_add];exact T.add_mem ha hb
    smul_mem' := by intro a b hb;change ((a*b:ℤ):A)∈T;rw [Int.cast_mul];exact int_mem hb a }
  let V : Ideal ℤ := {
    carrier := {b | ∃ a : ℤ, (a:A)+b*o.root ∈ T}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨a+b,?_⟩
      convert T.add_mem ha hb using 1
      push_cast;ring
    smul_mem' := by
      rintro x y ⟨a,ha⟩
      refine ⟨x*a,?_⟩
      rw [smul_eq_mul,Int.cast_mul,Int.cast_mul,mul_assoc,← mul_add]
      exact int_mem ha x }
  obtain ⟨c,hc,hc'⟩ := principal_pos U hn hn₁
  obtain ⟨b,hb,hb'⟩ := principal_pos V hn ⟨0,by rw [Int.cast_zero,zero_add];exact hn₂⟩
  obtain ⟨a,ha⟩ := (hb' b).mpr (dvd_refl _)
  have hc0 : (c:A) ∈ T := (hc' c).mpr (dvd_refl _)
  refine ⟨a,b,c,hb,hc,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨u,v,rfl⟩ := o.coords y
    obtain ⟨r,rfl⟩ := (hb' v).mp ⟨u,hy⟩
    have hx : ((u-r*a:ℤ):A) ∈ T := by
      convert T.sub_mem hy (int_mem ha r) using 1
      push_cast;ring
    obtain ⟨s,hs⟩ := (hc' (u-r*a)).mp hx
    refine ⟨r,s,?_⟩
    rw [show u=c*s+r*a by omega]
    push_cast;ring
  · rintro ⟨r,s,rfl⟩
    exact T.add_mem (int_mem ha r) (int_mem hc0 s)

variable [Fact p.Prime]

theorem period {T : AddSubgroup A} {n : ℤ} (hn : 0<n)
    (hn₁ : (n:A)∈T) (hn₂ : (n:A)*o.root∈T) :
    ∃ M : PeriodPair, ∀ x : ℂ, x∈M.lattice ↔ x∈T.map o.i.toAddMonoidHom := by
  obtain ⟨a,b,c,hb,hc,h⟩ := basis o hn hn₁ hn₂
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let z : ℍ := ⟨((a:ℂ)+b*f.w)/c,by
    rw [div_eq_mul_inv,← Complex.ofReal_intCast c,← Complex.ofReal_inv]
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
    have hc'' : 0 < (c:ℝ) := by exact_mod_cast hc
    simpa using mul_pos (mul_pos hb' f.w_im) (inv_pos.mpr hc'')⟩
  have he (r s : ℤ) : o.i (r*((a:A)+b*o.root)+s*c) = (c:ℂ)*(r*(z:ℂ)+s) := by
    simp only [map_add,map_mul,map_intCast,o.at_root,z]
    field_simp
  have hC : Nonempty (Chart (T.map o.i.toAddMonoidHom)) := by
    refine ⟨⟨c,z,hc',fun y => ⟨?_,?_⟩⟩⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨r,s,rfl⟩ := (h x).mp hx
      exact ⟨r,s,he r s⟩
    · rintro ⟨r,s,rfl⟩
      exact ⟨_,(h _).mpr ⟨r,s,rfl⟩,he r s⟩
  obtain ⟨C⟩ := hC
  exact ⟨C.pair,C.pair_mem⟩

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A]
  (e : A →+* ℤ_[2]) (I : (Ideal A)⁰) (u : ℤ_[2])

theorem period_level (m : ℕ) :
    ∃ M : PeriodPair, ∀ x : ℂ, x∈M.lattice ↔ x∈Lat o e I.val u m := by
  let n := Ideal.absNorm I.val
  have hn : 0<(n:ℤ) := by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  have hh (y : A) (hy : y∈I.val) : (2:A)^m*y ∈ H o e I.val m u := by
    refine ⟨I.val.mul_mem_left _ hy,diff o e u y,?_⟩
    simp only [diff,map_mul,map_pow,map_ofNat]
    ring
  apply period o (n:=2^m * n) (by positivity)
  · rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
    exact hh _ (Ideal.absNorm_mem I.val)
  · rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,mul_assoc]
    exact hh _ (I.val.mul_mem_right _ (Ideal.absNorm_mem I.val))


open _root_.DotsCurve.Center.Receiver.CM.Dyadic
omit [Fact p.Prime] [Ring.HasFiniteQuotients A] [IsDedekindDomain A] in
theorem next_coset {J : Ideal A} {m : ℕ} {a : ℂ}
    (ha : a∈Lat o e J u m) (na : a∉Lat o e J u (m+1)) :
    a+a∈Lat o e J u (m+1) ∧
    ∀ z : ℂ, z∈Lat o e J u m ↔ z∈Lat o e J u (m+1) ∨ z-a∈Lat o e J u (m+1) := by
  have odd (x : A) (hx : x∈J) (hn : o.i x ∉ Lat o e J u (m+1))
      (v : ℤ_[2]) (hv : diff o e u x=2^m*v) : red 1 v = 1 := by
    have hh : red 1 v ≠ 0 := by
      intro he
      apply hn
      refine ⟨x,⟨hx,?_⟩,rfl⟩
      rw [pow_succ,hv]
      exact mul_dvd_mul_left _ (by simpa using (red_zero 1 v).mp he)
    exact (by decide : ∀ t : ZMod 2, t≠0 → t=1) _ hh
  have same {z w : ℂ} (hz : z∈Lat o e J u m) (nz : z∉Lat o e J u (m+1))
      (hw : w∈Lat o e J u m) (nw : w∉Lat o e J u (m+1)) :
      z-w∈Lat o e J u (m+1) := by
    obtain ⟨x,⟨hx,v,hv⟩,rfl⟩ := hz
    obtain ⟨y,⟨hy,t,ht⟩,rfl⟩ := hw
    have hl : red 1 (v-t)=0 := by
      rw [map_sub,odd x hx nz v hv,odd y hy nw t ht,sub_self]
    refine ⟨x-y,⟨J.sub_mem hx hy,?_⟩,map_sub o.i _ _⟩
    rw [pow_succ,show diff o e u (x-y) = diff o e u x - diff o e u y by
      simp only [diff,map_sub];ring,hv,ht,←mul_sub]
    exact mul_dvd_mul_left _ (by simpa using (red_zero 1 (v-t)).mp hl)
  have he : Lat o e J u (m+1) ≤ Lat o e J u m := inclusion o e J u m 1
  refine ⟨by simpa using same ha na (neg_mem ha) (by simpa using na),fun z => ⟨?_,?_⟩⟩
  · intro hz
    exact or_iff_not_imp_left.mpr (same hz · ha na)
  · rintro (h|h)
    · exact he h
    simpa only [sub_add_cancel] using add_mem (he h) ha

def Atlas (T : AddSubgroup ℂ) : Prop :=
  ∃ L : PeriodPair, (∀ z : ℂ, z∈L.lattice ↔ z∈T) ∧ WP.Good L

theorem Atlas.at_pair {T : AddSubgroup ℂ} (h : Atlas T) {L : PeriodPair}
    (he : ∀ z : ℂ, z∈L.lattice ↔ z∈T) : WP.Good L := by
  obtain ⟨M,hM,hg⟩ := h
  exact hg.of_equal fun z => (he z).trans (hM z).symm

variable [CharZero A] [Fintype (ClassGroup A)]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  {π : A →+* ZMod N} (S : DyadicAt p π)
include S

theorem vertical (hm : p%8=7) (m : ℕ) : Atlas (Lat o e I.val u m) := by
  induction m with
  | zero =>
    obtain ⟨a,b,_,_,h,h'⟩ := turn o S hm I
    have he : H o e I.val 0 u=I.val.toAddSubgroup := by
      ext z; change (_ ∧ (2:ℤ_[2])^0 ∣ _) ↔ z∈I.val
      rw [pow_zero,and_iff_left (one_dvd _)]
    unfold Tate.Lat
    rw [he]
    exact ⟨lat o I,lat_iff o I,h.good h'⟩
  | succ m ih =>
    by_cases he : Lat o e I.val u m ≤ Lat o e I.val u (m+1)
    · rw [le_antisymm (inclusion o e I.val u m 1) he]; exact ih
    have hex : ∃ a∈Lat o e I.val u m, a ∉ Lat o e I.val u (m+1) := by
      by_contra! hh
      exact he fun x hx => hh x hx
    obtain ⟨a,ha,na⟩ := hex
    obtain ⟨ta,pre⟩ := next_coset o e u ha na
    obtain ⟨M,hM,hg⟩ := ih
    obtain ⟨L,hL⟩ := period_level o e I u (m+1)
    have cov : WP.Cover L M 1 a :=
      ⟨one_ne_zero,(hL _).not.mpr na,(hL _).mpr ta,
        fun z => by rw [one_mul,hM,hL,hL,pre]⟩
    exact ⟨L,hL,cov.back hg⟩

variable {o e} {n : ℕ}
theorem pair (hm : p%8=7) (hN : 0<N) (hd : 2∣N) (D : Fibre e o n)
    (hi : Clean I.val N) (t : (ZMod (2^(n+2)))ˣ) :
    let G := D.orbit I.val t
    Atlas ((level π G).map o.i.toAddMonoidHom) ∧ Atlas (G.map o.i.toAddMonoidHom) ∧
      Nonempty (ZMod N ≃+ (isogeny π o G).ker) := by
  refine ⟨?_,?_,exact_level π o (D.cover π hd hi t)⟩
  · let J : (Ideal A)⁰ := ⟨I.val ⊓ RingHom.ker π,mem_nonZeroDivisors_of_ne_zero (by
      have hx : (N:A)*(Ideal.absNorm I.val:A) ∈ (I.val ⊓ RingHom.ker π : Ideal A) :=
        ⟨I.val.mul_mem_left _ (Ideal.absNorm_mem I.val),by simp⟩
      intro he
      rw [he] at hx
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
        (Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I).ne') hx)⟩
    obtain ⟨a,rfl⟩ := redU_onto (by omega : 1≤n+2) t
    dsimp only [Fibre.orbit]
    rw [D.toSplit.same_line]
    have hh := vertical o e J a S hm (n+2)
    unfold Tate.Lat at hh
    rw [linked o e D] at hh
    exact hh
  · obtain ⟨a,rfl⟩ := redU_onto (by omega : 1≤n+2) t
    have hh := vertical o e I a S hm (n+2)
    unfold Tate.Lat at hh
    rw [linked o e D] at hh
    exact hh

end DotsCurve.Center.Receiver.CM.Lambda
#print axioms DotsCurve.Center.Receiver.WP.Mark.good
#print axioms DotsCurve.Center.Receiver.WP.Cover.back
#print axioms DotsCurve.Center.Receiver.CM.Lambda.vertical
#print axioms DotsCurve.Center.Receiver.CM.Lambda.pair
