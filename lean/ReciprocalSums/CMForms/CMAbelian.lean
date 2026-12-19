import ReciprocalSums.CMForms.CMExact
import ReciprocalSums.CMForms.CMJOrbit

/-! Arbitrary finite quotients, including noncyclic even kernels.
Compare the *same* torsion subgroup and the *same* algebraic
coordinates in two complex embeddings. We use differences to cancel
the affine offset, and then a ratio to cancel the differential. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Transfer.Super
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Diophantine.Division PeriodPair ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical
variable {ι η : AA →+* ℂ} {L M P Q : PeriodPair} {a b c d : ℂ} {N : ℕ}
    {m : AA} {J : Type*} [AddCommGroup J]

/- period finite period decomposition, with J arbitrary in place of ZMod N. -/
variable (C : Cover L P J)

theorem distinct (i j : J) : C.rep i-C.rep j ∈ L.lattice ↔ i=j := by
  constructor
  · intro h
    have ha := C.add (i-j) j
    rw [sub_add_cancel] at ha
    apply sub_eq_zero.mp
    apply C.sep
    simpa only [show C.rep (i-j)+C.rep j-C.rep i+(C.rep i-C.rep j)=C.rep (i-j)
      by abel] using L.lattice.add_mem ha h
  · rintro rfl
    rw [sub_self]
    exact L.lattice.zero_mem

private def index : J × L.lattice → P.lattice :=
  fun u => ⟨u.2.val-C.rep u.1,P.lattice.sub_mem (C.le u.2.property) (C.mem _)⟩

private theorem bij : Function.Bijective (index C) := by
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ he
    have hh : s.val-C.rep i=t.val-C.rep j := Subtype.ext_iff.mp he
    have hij : i=j := by
      apply (distinct C i j).mp
      have eq : C.rep i-C.rep j=s.val-t.val := by
        calc
          _ = s.val-t.val - ((s.val-C.rep i)-(t.val-C.rep j)) := by abel
          _ = _ := by rw [hh,sub_self,sub_zero]
      rw [eq]
      exact L.lattice.sub_mem s.property t.property
    subst j
    exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp hh))
  · intro s
    obtain ⟨j,hj⟩ := C.all (-s.val) (P.lattice.neg_mem s.property)
    have hm : s.val+C.rep j ∈ L.lattice := by
      rw [show s.val+C.rep j= -(-s.val-C.rep j) by abel]
      exact L.lattice.neg_mem hj
    exact ⟨(j,⟨_,hm⟩),Subtype.ext (add_sub_cancel_right s.val (C.rep j))⟩

variable [Fintype J]

theorem periods (z w : ℂ) :
    ℘[P] z-℘[P] w = ∑ j, (℘[L] (z+C.rep j)-℘[L] (w+C.rep j)) := by
  let e := Equiv.ofBijective (index C) (bij C)
  have h := e.hasSum_iff.mpr ((P.hasSum_weierstrassP z).sub (P.hasSum_weierstrassP w))
  refine HasSum.unique (HasSum.prod_fiberwise h ?_)
    (hasSum_fintype (fun j => ℘[L] (z+C.rep j)-℘[L] (w+C.rep j)))
  intro j
  refine ((L.hasSum_weierstrassP (z+C.rep j)).sub
    (L.hasSum_weierstrassP (w+C.rep j))).congr_fun ?_
  intro t
  change 1/(z-(t.val-C.rep j))^2-1/(t.val-C.rep j)^2-
      (1/(w-(t.val-C.rep j))^2-1/(t.val-C.rep j)^2)=
    1/(z+C.rep j-t.val)^2-1/t.val^2-(1/(w+C.rep j-t.val)^2-1/t.val^2)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    show z-(t.val-C.rep j)=z+C.rep j-t.val by abel,
    show w-(t.val-C.rep j)=w+C.rep j-t.val by abel]

variable (D : Mark L a b) (h:ι m=WP.lam L a b) (hn:0<N)
  (ht:∀j:J,N • j=0)

def diff (F:J →+ Points m) (x y:Points m) :=
  ∑j:J, (xc (x+F j)-xc (y+F j))

def code (F:J →+ Points m) (x y:Points m) :=
  (jr (diff F (x+y) x / diff F y x))⁻¹

include C in
omit [Fintype J] in
theorem away {z:ℂ} (hz:z∉P.lattice) (j:J) : z+C.rep j∉L.lattice := by
  intro he
  exact hz (by simpa only [add_sub_cancel_right] using
    P.lattice.sub_mem (C.le he) (C.mem j))

theorem read_diff (s t:grid L) (hs:(s:ℂ)∉P.lattice) (ht':(t:ℂ)∉P.lattice) :
    ι (diff (C.kernel D ι h hn ht) (D.table ι h s) (D.table ι h t)) =
      (℘[P] s-℘[P] t)/(℘[L] b-℘[L] a) := by
  rw [diff,map_sum,periods C,Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sub]
  change ι ((D.table ι h s+D.table ι h (C.source hn ht i)).xRep 0)-
    ι ((D.table ι h t+D.table ι h (C.source hn ht i)).xRep 0)=_
  rw [←map_add,←map_add,D.abscissa ι h _ (away C hs i),
    D.abscissa ι h _ (away C ht' i)]
  change WP.x L a b ((s:ℂ)+C.rep i)-WP.x L a b ((t:ℂ)+C.rep i)=_
  rw [WP.x,WP.x,←sub_div,sub_sub_sub_cancel_right]

theorem at_marks (s t:grid L) (H : WP.Mark P (s:ℂ) (t:ℂ)) :
    ι (code (C.kernel D ι h hn ht) (D.table ι h s) (D.table ι h t)) =
      cusp P.lattice.toAddSubgroup := by
  let F := C.kernel D ι h hn ht
  let T := D.table ι h
  let μ := diff F (T s+T t) (T s) / diff F (T t) (T s)
  have he : ι μ=WP.lam P s t := by
    unfold μ T F
    rw [map_div₀,←map_add,read_diff C D h hn ht _ _ H.nc H.na,
      read_diff C D h hn ht _ _ H.nb H.na,H.lam_x,WP.x]
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr D.hd) _ _
  obtain ⟨H'⟩ := Mark.exists_of_periods H.na H.nb H.ta H.tb H.ba
  exact jr_cusp (⟨H',μ,he⟩ : Frame ι P (s:ℂ) (t:ℂ))

omit [Fintype J] in
theorem belongs (s:grid L) :
    (s:ℂ)∈P.lattice ↔ D.table ι h s∈(C.kernel D ι h hn ht).range := by
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := C.all _ hz
    exact ⟨j,((D.residue ι h s (C.source hn ht j)).mpr hj).symm⟩
  · rintro ⟨j,hj⟩
    have h₁ := (D.residue ι h s (C.source hn ht j)).mp hj.symm
    change (s:ℂ)-C.rep j∈L.lattice at h₁
    simpa only [sub_add_cancel] using P.lattice.add_mem (C.le h₁) (C.mem j)

variable (U : Cover M Q J) (E:Mark M c d) (e:η m=WP.lam M c d)
    (hf:C.kernel D ι h hn ht = U.kernel E η e hn ht)
include hf in
omit [Fintype J] in
theorem matching {s:grid L} {u:grid M} (hu:D.table ι h s=E.table η e u) :
    (s:ℂ)∈P.lattice ↔ (u:ℂ)∈Q.lattice := by
  rw [belongs C D h hn ht,belongs U E e hn ht,hf,hu]

include hf in
omit [Fintype J] in
theorem co_mark {s t:grid L} {u v:grid M} (hu:D.table ι h s=E.table η e u)
    (hv:D.table ι h t=E.table η e v) (H:WP.Mark P s t) : WP.Mark Q u v := by
  refine ⟨mt (matching C D h hn ht U E e hf hu).mpr H.na,
    (matching C D h hn ht U E e hf (s:=s+s) (u:=u+u) (by rw [map_add,map_add,hu])).mp H.ta,
    mt (matching C D h hn ht U E e hf hv).mpr H.nb,
    (matching C D h hn ht U E e hf (s:=t+t) (u:=v+v) (by rw [map_add,map_add,hv])).mp H.tb,
    mt (matching C D h hn ht U E e hf (s:=t-s) (u:=v-u)
      (by rw [map_sub,map_sub,hv,hu])).mpr H.sep⟩

include C hn ht in
omit [Fintype J] in
theorem over_grid {z:ℂ} (hz:z+z∈P.lattice) : z∈grid L := by
  obtain ⟨i,hi⟩ := C.all _ hz
  have h₁ : N • C.rep i∈L.lattice := by
    simpa only [ht i,C.zero,sub_zero] using C.nrep N i
  refine ⟨N*2,Nat.mul_pos hn (by decide),?_⟩
  rw [mul_smul,two_smul]
  simpa only [smul_sub,sub_add_cancel] using
    L.lattice.add_mem (L.lattice.toAddSubgroup.nsmul_mem hi N) h₁

include hf in
theorem common : ∃x:AA,ι x=cusp P.lattice.toAddSubgroup ∧
    η x=cusp Q.lattice.toAddSubgroup := by
  have H := WP.standard P
  let s : grid L := ⟨P.ω₁/2,over_grid C hn ht H.ta⟩
  let t : grid L := ⟨P.ω₂/2,over_grid C hn ht H.tb⟩
  let B : Frame η M c d := ⟨E,m,e⟩
  have to_other (x:grid L) : ∃y:grid M,D.table ι h x=E.table η e y := by
    obtain ⟨k,hk,hx⟩ := x.property
    obtain ⟨y,hy⟩ := B.hit hk (D.table ι h x) ((D.order ι h x k).mpr hx)
    exact ⟨y,hy.symm⟩
  obtain ⟨u,hu⟩ := to_other s
  obtain ⟨v,hv⟩ := to_other t
  refine ⟨_,at_marks C D h hn ht s t H,?_⟩
  rw [hf,hu,hv]
  exact at_marks U E e hn ht u v (co_mark C D h hn ht U E e hf hu hv H)

end ReciprocalSums.ComplexMultiplication.Analytic.Transfer.Super
end

/-! One commensurable recipient lattice for each actual
cut-group element. At each fixed modulus a single coefficient
transports *every* point of the corresponding torsion plane.
There is no principality hypothesis on the recipient lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.Selmer ReciprocalSums.Frobenius PeriodPair
open scoped Classical
variable {L M : PeriodPair} {a b c d : ℂ}
    {ι₀ η : AA →+* ℂ} {p N k : ℕ} {χ : Quad ℚ}
    {A : Type} [CommRing A] {f:Form p N} {o:Oriented A f}

def Principal (o:Oriented A f) (L:PeriodPair) : Prop :=
  ∀ z:ℂ,z∈L.lattice ↔ ∃x:A,o.i x=z

theorem Principal.one (h:Principal o L) : (1:ℂ)∈L.lattice :=
  (h 1).mpr ⟨1,map_one _⟩

theorem Principal.stable (h:Principal o L) : Acts o L := by
  intro x z hz
  obtain ⟨y,rfl⟩ := (h z).mp hz
  exact (h _).mpr ⟨x*y,map_mul _ _ _⟩

theorem Principal.inside (h:Principal o L) (hM:Acts o M) (h₁:(1:ℂ)∈M.lattice) :
    L.lattice≤M.lattice := by
  intro z hz
  obtain ⟨x,rfl⟩ := (h z).mp hz
  simpa only [mul_one] using hM x 1 h₁

theorem Principal.bound [Fact p.Prime] (h:Principal o L) (hM:Acts o M) (h₁:M.ω₁=1) :
    ∃ n:ℕ,0<n ∧ ∀z∈M.lattice,n • z∈L.lattice := by
  have ht : o.i o.root∈M.lattice := by
    simpa only [h₁,mul_one] using hM o.root _ M.ω₁_mem_lattice
  obtain ⟨r,s,he⟩ := mem_lattice.mp ht
  rw [h₁,mul_one] at he
  have hs : s≠0 := by
    intro h0
    rw [h0,Int.cast_zero,zero_mul,add_zero,o.at_root] at he
    exact f.w_im.ne (by simpa using congrArg Complex.im he)
  refine ⟨s.natAbs,Int.natAbs_pos.mpr hs,?_⟩
  intro z hz
  obtain ⟨x,y,hz'⟩ := mem_lattice.mp hz
  rw [h₁,mul_one] at hz'
  have hu : s • z∈L.lattice := by
    apply (h _).mpr
    refine ⟨(s:A)*x+(y:A)*(o.root-r),?_⟩
    simp only [map_add,map_mul,map_sub,map_intCast,zsmul_eq_mul]
    rw [←hz',←he];ring
  rw [nsmul_eq_mul,←Int.cast_natCast,Int.natCast_natAbs]
  rw [zsmul_eq_mul] at hu
  rcases le_total 0 s with h₀ | h₀
  · rwa [abs_of_nonneg h₀]
  · rw [abs_of_nonpos h₀,Int.cast_neg,neg_mul]
    exact L.lattice.neg_mem hu

theorem normalized (H:Mark M c d) :
    ∃ (P:PeriodPair) (x y:ℂ) (_:Mark P x y),P.ω₁=1 ∧ WP.lam M c d=WP.lam P x y := by
  let α := M.ω₁
  have ha : α≠0 := M.indep.ne_zero 0
  let P := pull M α ha
  have h : ∀z:ℂ, α*z∈M.lattice ↔ z∈P.lattice := pull_iff M ha
  have hu : α*(c/α)=c := mul_div_cancel₀ _ ha
  have hv : α*(d/α)=d := mul_div_cancel₀ _ ha
  have S : WP.Mark P (c/α) (d/α) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [←h,hu];exact H.ha
    · rw [←h,mul_add,hu];exact H.ta
    · rw [←h,hv];exact H.hb
    · rw [←h,mul_add,hv];exact H.tb
    · rw [←h,mul_sub,hu,hv];exact H.old.sep
  have hE : WP.Mark M (α*(c/α)) (α*(d/α)) := by rw [hu,hv];exact H.old
  have hh := WP.similar_lam ha h S hE
  rw [hu,hv] at hh
  obtain ⟨D⟩ := Mark.exists_of_periods S.na S.nb S.ta S.tb S.ba
  exact ⟨P,c/α,d/α,D,div_self ha,hh⟩

structure Motion (h:Principal o L) (B:Frame ι₀ L a b) (η:AA→+*ℂ) where
  P : PeriodPair
  x : ℂ
  y : ℂ
  E : Mark P x y
  e : η B.μ=WP.lam P x y
  one : (1:ℂ)∈P.lattice
  stable : Acts o P
  n : ℕ
  pos : 0<n
  bound : ∀z∈P.lattice,n • z∈L.lattice
  move : ∀u:grid L,∀v:grid P,B.D.table ι₀ B.eq u=E.table η e v →
      ∀ x:A,B.D.table ι₀ B.eq (grid_mul (h.stable x) u)=E.table η e (grid_mul (stable x) v)

theorem motion [Fact p.Prime] (h:Principal o L) (B:Frame ι₀ L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (g:cutGroup χ) :
    Nonempty (Motion h B (ι₀.comp g.val.toRingHom)) := by
  let η := ι₀.comp g.val.toRingHom
  obtain ⟨M,c,d,H,hH⟩ := B.D.another B.eq η
  obtain ⟨P,x,y,E,h₁,hE⟩ := normalized H
  have e : η B.μ=WP.lam P x y := hH.trans hE
  obtain ⟨K,hK⟩ := integral_action o B.D B.eq E e h.stable hp (cut_scale o hχ g ι₀)
  obtain ⟨n,hn,ht⟩ := h.bound K h₁
  exact ⟨⟨P,x,y,E,e,h₁ ▸ P.ω₁_mem_lattice,K,n,hn,ht,hK⟩⟩

variable {h:Principal o L} {B:Frame ι₀ L a b}
namespace Motion
variable (R:Motion h B η)

theorem inside : L.lattice≤R.P.lattice := h.inside R.stable R.one

structure Factor (k:ℕ) where
  c : ℂ
  mem : c∈R.P.lattice
  pos : 0<k
  read : ∀ (t:grid L),k • (t:ℂ)∈L.lattice → ∃v:grid R.P,
    (v:ℂ)=(t:ℂ)*c ∧ B.D.table ι₀ B.eq t=R.E.table η R.e v

theorem factor (hk:0<k) : Nonempty (R.Factor k) := by
  have he : k • ((1:ℂ)/k)=1 := by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  let u:grid L := ⟨1/k,k,hk,by rw [he];exact h.one⟩
  obtain ⟨v,hv⟩ := partner B.D B.eq R.E R.e u
  have hw : k • (v:ℂ)∈R.P.lattice := by
    rw [←R.E.order η R.e,←hv]
    exact (B.D.order ι₀ B.eq u k).mpr (by change k • ((1:ℂ)/k)∈L.lattice;rw [he];exact h.one)
  refine ⟨⟨k • (v:ℂ),hw,hk,?_⟩⟩
  intro t ht
  obtain ⟨x,hx⟩ := (h _).mp ht
  have es : grid_mul (h.stable x) u=t := by
    apply Subtype.ext
    change o.i x*(1/k)=(t:ℂ)
    rw [hx,nsmul_eq_mul]
    have h0 : (k:ℂ)≠0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
  refine ⟨grid_mul (R.stable x) v,?_,?_⟩
  · change o.i x*(v:ℂ)=(t:ℂ)*(k • (v:ℂ))
    rw [hx,nsmul_eq_mul,nsmul_eq_mul];ring
  · rw [←es]
    exact R.move u v hv x

variable {R} (T:R.Factor k)

theorem Factor.span (z:ℂ) (hz:z∈R.P.lattice) :
    ∃x:A,∃w∈R.P.lattice,z=o.i x*T.c+k • w := by
  have he : k • (z/k)=z := by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr T.pos.ne')]
  let v:grid R.P := ⟨z/k,k,T.pos,by rwa [he]⟩
  obtain ⟨u,hu⟩ := partner R.E R.e B.D B.eq v
  have ht : k • (u:ℂ)∈L.lattice := by
    rw [←B.D.order ι₀ B.eq,←hu]
    exact (R.E.order η R.e v k).mpr (by change k • (z/k)∈_;rwa [he])
  obtain ⟨w,hw,hs⟩ := T.read u ht
  have heq : (v:ℂ)-(w:ℂ)∈R.P.lattice :=
    (R.E.residue η R.e v w).mp (hu.trans hs)
  obtain ⟨x,hx⟩ := (h _).mp ht
  refine ⟨x,_,heq,?_⟩
  change z=o.i x*T.c+k • (z/k-(w:ℂ))
  rw [hw,hx,smul_sub,he,nsmul_eq_mul,nsmul_eq_mul];ring

end Motion
end ReciprocalSums.ComplexMultiplication.Analytic.Transfer
end

/-! With one fixed cut-group element, one fixed recipient
lattice, and one fixed denominator, all intermediate lattices are
transported by a *single* coefficient. The intermediate lattice
need not be stable under the order. No point-field assumption on
the original or on the transported j-invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.Frobenius PeriodPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open scoped Classical
variable {L P Q U V W : PeriodPair} {a b : ℂ}
    {ι₀ η ξ : AA →+* ℂ} {p N k n : ℕ} {χ : Quad ℚ}
    {A : Type} [CommRing A] {f:Form p N} {o:Oriented A f}
    {h:Principal o L} {B:Frame ι₀ L a b}
    {R:Motion h B η} {S:Motion h B ξ}
    {T:R.Factor k} {Z:S.Factor k}

def Between (L P:PeriodPair) (k:ℕ) : Prop :=
  L.lattice≤P.lattice ∧ ∀z∈P.lattice,k • z∈L.lattice

theorem Between.enlarge (b:Between L P n) (hd:n∣k) : Between L P k := by
  refine ⟨b.1,?_⟩
  intro z hz
  obtain ⟨r,rfl⟩ := hd
  rw [mul_comm,mul_smul]
  exact L.lattice.toAddSubgroup.nsmul_mem (b.2 _ hz) r

structure Passed (T:R.Factor k) (P Q:PeriodPair) : Prop where
  law : ∀z:ℂ,z∈Q.lattice ↔ ∃t∈P.lattice,z-t*T.c∈R.P.lattice
  common : ∃x:AA,ι₀ x=cusp P.lattice.toAddSubgroup ∧ η x=cusp Q.lattice.toAddSubgroup

theorem Motion.Factor.passage (T:R.Factor k) (b₀:Between L P k) :
    ∃Q:PeriodPair,Passed T P Q := by
  obtain ⟨J,inst,fin,ht,⟨C⟩⟩ := finite_cover B b₀.1 T.pos (fun v => b₀.2 v v.property)
  let : Fintype J := Fintype.ofFinite J
  let F := C.kernel B.D ι₀ B.eq T.pos ht
  let B' : Frame η R.P R.x R.y := ⟨R.E,B.μ,R.e⟩
  obtain ⟨Q,U,hu⟩ := B'.quotient F (C.kernel_injective B.D ht ι₀ B.eq T.pos) T.pos ht
  have hf : C.kernel B.D ι₀ B.eq T.pos ht=U.kernel R.E η R.e T.pos ht := hu.symm
  refine ⟨Q,?_,Super.common C B.D B.eq T.pos ht U R.E R.e hf⟩
  intro z
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := U.all z hz
    obtain ⟨v,hv,he⟩ := T.read (C.source T.pos ht j) (b₀.2 _ (C.mem j))
    have hc : R.E.table η R.e (U.source T.pos ht j)=R.E.table η R.e v := by
      rw [←he]
      exact DFunLike.congr_fun hf.symm j
    have hm := (R.E.residue η R.e _ _).mp hc
    change U.rep j-(v:ℂ)∈R.P.lattice at hm
    rw [hv] at hm
    refine ⟨C.rep j,C.mem j,?_⟩
    change U.rep j-C.rep j*T.c∈R.P.lattice at hm
    simpa only [sub_add_sub_cancel] using R.P.lattice.add_mem hj hm
  · rintro ⟨t,ht',hz⟩
    let u:grid L := ⟨t,k,T.pos,b₀.2 t ht'⟩
    obtain ⟨v,hv,he⟩ := T.read u (b₀.2 t ht')
    have hm := (Super.matching C B.D B.eq T.pos ht U R.E R.e hf he).mp ht'
    rw [hv] at hm
    change t*T.c∈Q.lattice at hm
    simpa only [sub_add_cancel] using Q.lattice.add_mem (U.le hz) hm

namespace Passed

theorem embeds (s:Passed T P Q) : R.P.lattice≤Q.lattice := by
  intro z hz
  exact (s.law z).mpr ⟨0,P.lattice.zero_mem,by simpa only [zero_mul,sub_zero] using hz⟩

theorem multiplies (s:Passed T P Q) (z:ℂ) (hz:z∈P.lattice) : z*T.c∈Q.lattice := by
  exact (s.law _).mpr ⟨z,hz,by rw [sub_self];exact R.P.lattice.zero_mem⟩

theorem increase (s:Passed T P Q) (b₀:Between L P n) :
    Between L Q (n*R.n) := by
  refine ⟨le_trans R.inside s.embeds,?_⟩
  intro z hz
  obtain ⟨t,ht,hz'⟩ := (s.law _).mp hz
  obtain ⟨x,hx⟩ := (h _).mp (b₀.2 t ht)
  have hu : n • z ∈ R.P.lattice := by
    have hb := R.stable x T.c T.mem
    rw [hx,smul_mul_assoc] at hb
    simpa only [smul_sub,sub_add_cancel] using
      R.P.lattice.add_mem (R.P.lattice.toAddSubgroup.nsmul_mem hz' n) hb
  rw [mul_comm,mul_smul]
  exact R.bound _ hu

theorem multiply (s:Passed T U V) (l:S.P.lattice≤U.lattice) (d:S.n∣k)
    {x y:ℂ} (hx:x∈R.P.lattice) (hy:y∈S.P.lattice) :
    x*y∈V.lattice := by
  obtain ⟨u,r,hr,eq⟩ := T.span x hx
  have hk : k • y∈L.lattice := by
    obtain ⟨w,hw⟩ := d
    rw [hw,mul_comm,mul_smul]
    exact L.lattice.toAddSubgroup.nsmul_mem (S.bound y hy) w
  obtain ⟨v,hv⟩ := (h _).mp hk
  have h₁ := s.multiplies _ (l (S.stable u y hy))
  have h₂ := s.embeds (R.stable v r hr)
  have ht : x*y=(o.i u*y)*T.c+o.i v*r := by
    rw [eq,hv,nsmul_eq_mul,nsmul_eq_mul];ring
  rw [ht]
  exact V.lattice.add_mem h₁ h₂

theorem commute_le (r:Passed T P Q) (s:Passed Z P U)
    (rs:Passed Z Q W) (sr:Passed T U V) (hd:S.n∣k) : W.lattice≤V.lattice := by
  intro z hz
  obtain ⟨t,ht,hz'⟩ := (rs.law z).mp hz
  obtain ⟨u,hu,ht'⟩ := (r.law t).mp ht
  have h₁ := sr.multiplies _ (s.multiplies u hu)
  have h₂ := sr.multiply s.embeds hd ht' Z.mem
  have h₃ := sr.multiply s.embeds hd R.one hz'
  have e : z=u*Z.c*T.c+(t-u*T.c)*Z.c+1*(z-t*Z.c) := by ring
  rw [e]
  exact V.lattice.add_mem (V.lattice.add_mem h₁ h₂) h₃

theorem commute (r:Passed T P Q) (s:Passed Z P U)
    (rs:Passed Z Q W) (sr:Passed T U V) (hr:R.n∣k) (hs:S.n∣k) :
    W.lattice=V.lattice :=
  le_antisymm (commute_le r s rs sr hs) (commute_le s r sr rs hr)

theorem action (s:Passed T P Q) {x:AA} (hx:ι₀ x=cusp P.lattice.toAddSubgroup) :
    η x=cusp Q.lattice.toAddSubgroup := by
  obtain ⟨y,hy,hz⟩ := s.common
  exact (congrArg η (ι₀.injective (hx.trans hy.symm))).trans hz

/-- No dependence on a choice of recipient frame, nor on its
normalization, denominator or lift of the torsion generator. -/
theorem unique {n':ℕ} {R':Motion h B η} {U':R'.Factor n'}
    (s:Passed T P Q) (t:Passed U' P U) :
    cusp Q.lattice.toAddSubgroup=cusp U.lattice.toAddSubgroup := by
  obtain ⟨x,hx,hy⟩ := s.common
  exact hy.symm.trans (t.action hx)

end Passed

theorem commute_at [Fact p.Prime] (base:Principal o L) (B:Frame ι₀ L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (hn:0<n) (H:Between L P n)
    {x:AA} (hx:ι₀ x=cusp P.lattice.toAddSubgroup) (g t:cutGroup χ) :
    g.val (t.val x)=t.val (g.val x) := by
  obtain ⟨G⟩ := motion base B hp hχ g
  obtain ⟨F⟩ := motion base B hp hχ t
  let d := n*(G.n*F.n)
  have hd : 0<d := Nat.mul_pos hn (Nat.mul_pos G.pos F.pos)
  have hd₁ : n*G.n∣d := ⟨F.n,mul_assoc n G.n F.n |>.symm⟩
  have hd₂ : n*F.n∣d := ⟨G.n,by unfold d;ring⟩
  have h₀ : Between L P d := H.enlarge (dvd_mul_right n _)
  obtain ⟨T⟩ := G.factor hd
  obtain ⟨Z⟩ := F.factor hd
  obtain ⟨Q,r⟩ := T.passage h₀
  obtain ⟨U,s⟩ := Z.passage h₀
  obtain ⟨W,rs⟩ := Z.passage ((r.increase H).enlarge hd₁)
  obtain ⟨V,sr⟩ := T.passage ((s.increase H).enlarge hd₂)
  have he := Passed.commute r s rs sr ((dvd_mul_left _ _).trans hd₁)
    ((dvd_mul_left _ _).trans hd₂)
  have h₁ : ι₀ (g.val (t.val x))=cusp V.lattice.toAddSubgroup :=
    sr.action (x:=t.val x) (s.action hx)
  have h₂ : ι₀ (t.val (g.val x))=cusp W.lattice.toAddSubgroup :=
    rs.action (x:=g.val x) (r.action hx)
  apply ι₀.injective
  rw [h₁,h₂,he]

theorem killed_by_derived (χ : Quad ℚ) (x:AA)
    (h:∀ g t:cutGroup χ,g.val (t.val x)=t.val (g.val x))
    (w:cutGroup χ) (hw:w∈(commutator (cutGroup χ)).topologicalClosure) :
    w.val x=x := by
  let U := MulAction.stabilizer (Γ ℚ) x
  let H := U.comap (cutGroup χ).subtype
  have hU : IsOpen (U:Set (Γ ℚ)) := stabilizer_isOpen_of_isIntegral (K:=ℚ) x
  have hH : IsClosed (H:Set (cutGroup χ)) :=
    (U.isClosed_of_isOpen hU).preimage continuous_subtype_val
  have ht : commutator (cutGroup χ) ≤ H := by
    apply Subgroup.commutator_le.mpr
    intro g _ t _
    rw [commutatorElement_def,mul_assoc (g*t)]
    change (g*t).val ((g⁻¹).val ((t⁻¹).val x))=x
    rw [h g⁻¹ t⁻¹]
    change (g*t*(t⁻¹*g⁻¹)).val x=x
    rw [←mul_inv_rev,mul_inv_cancel]
    rfl
  exact (commutator (cutGroup χ)).topologicalClosure_minimal ht hH hw

end ReciprocalSums.ComplexMultiplication.Analytic.Transfer
end
