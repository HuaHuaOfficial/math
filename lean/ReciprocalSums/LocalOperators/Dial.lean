import ReciprocalSums.LocalOperators.Band
import ReciprocalSums.LocalOperators.Foundry
import ReciprocalSums.WeilPairing.Circle
import ReciprocalSums.Arithmetic.IsoGeom

/-! Eliminating the moving length. The U-depth of an e-jet
on the primitive θ-clock has a bound depending only on d,n,e. More
generally every polynomial annihilator of its readout acts by zero on
the genuine geometric cochains. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open Matrix ReciprocalSums.DescentCohomology.Dual IsLocalRing
open scoped Classical Matrix
variable {n a b c d e:ℕ} {J:Type} [Fintype J] [DecidableEq J]

theorem even_matrix {A:Axis J} (h:Nine.residual (Pencil A).det=PowerSeries.X^d)
    (n e:ℕ) (i j:J):
    (2:Store n)^e ∣ ((cycle n A)^(d*(2^n*e))) i j:=by
  obtain ⟨hd,hl,hm⟩:=value_ring two_adic_irreducible n
  have he:character ℤ_[2] n-1=gap n:=by
    change zeta n-1=gap n
    rw [←zeta_gap]
    abel
  rw [he] at hm
  have hn:=nil_mod (n:=n) h
  rw [←map_pow] at hn
  have hb (u v:J) : gap n ∣ ((cycle n A)^d) u v:=by
    rw [←Ideal.mem_span_singleton,←hm,←residue_eq_zero_iff]
    exact congrArg (fun W=>W u v) hn
  choose Q hQ using hb
  have hA:(cycle n A)^d=gap n • (Matrix.of Q:Matrix J J (Store n)):=by
    ext u v
    rw [Matrix.smul_apply,smul_eq_mul]
    exact hQ u v
  rw [pow_mul,hA,smul_pow,Matrix.smul_apply,smul_eq_mul]
  exact dvd_mul_of_dvd_left (gap_bound (n:=n) (e:=e) le_rfl) _

omit [DecidableEq J] in
theorem nil_action {w:J→Dual.Char (Store n)} {A:Matrix J J (Store n)}
    (hw:∀j,Depth e (w j)) (ha:∀i j,(2:Store n)^e∣A i j):
    transpose_action A w=0:=by
  funext i
  apply AddMonoidHom.ext
  intro z
  exact Finset.sum_eq_zero fun j _=>(hw j).loss (dvd_mul_of_dvd_left (ha i j) z)

variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}


variable {l:J→Dual.Char (Cell m D s v I F a b c)} {w:J→Dual.Char (Store n)} {W:Sender (Cell m D s v I F a b c) n}

omit [DecidableEq J] [Fintype J] in
theorem Reads.empty (h:Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l W (0:J→Dual.Char (Store n)))
    (hi:Function.Injective (probes (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (b+1))):W=0:=by
  apply h.unique _ hi
  exact ⟨fun z=>by simp,fun i z=>by simp⟩

theorem tail {A:Axis J} (h:Nine.residual (Pencil A).det=PowerSeries.X^d)
    (hi:Function.Injective (probes (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (b+1)))
    (hw:∀j,Depth e (w j))
    (hv:∀j:ℕ,Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^j).toAddMonoidHom.comp W)
      (transpose_action ((cycle n A)^j) w)) (z:Store n):
    ((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^(d*(2^n*e))) (W z)=0:=by
  have he:=hv (d*(2^n*e))
  rw [nil_action hw (even_matrix h n e)] at he
  exact DFunLike.congr_fun (he.empty hi) z

omit [DecidableEq J] [Fintype J] in
theorem tail_board {q:ℕ} (hz:∀z:Store n,((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^q) (W z)=0)
    (j:Dial n) (g:Γ K) (i:ℕ) (ht:q ≤ i):board W j g i=0:=by
  have hh:=u_power (W (tag j)) q g 0 (i-q)
  rw [Nat.sub_add_cancel ht,hz] at hh
  exact hh.symm


def evaluate (W:Sender (Cell m D s v I F a b c) n) (p:Polynomial (Store n)) : Sender (Cell m D s v I F a b c) n where
  toFun z:=∑j∈Finset.range (p.natDegree+1), ((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^j) (W (p.coeff j*z))
  map_zero':=by simp
  map_add' x y:=by simp only [mul_add,map_add,Finset.sum_add_distrib]

theorem relation {B:Matrix J J (Store n)}
    (hv:∀j:ℕ,Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^j).toAddMonoidHom.comp W)
      (transpose_action (B^j) w)) (p:Polynomial (Store n)):
    Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (evaluate W p) (transpose_action (Polynomial.aeval B p) w):=by
  let A:=Finset.range (p.natDegree+1)
  have he (z:Store n):evaluate W p z=∑j∈A,((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^j) (W (p.coeff j*z)):=rfl
  refine ⟨fun z=>?_,fun i z=>?_⟩
  · rw [he,map_sum,he]
    refine Finset.sum_congr rfl fun j _=>?_
    have hh:=(hv j).gap_action (p.coeff j*z)
    rw [mul_left_comm] at hh
    exact hh
  · rw [he,map_sum]
    change _=∑k,w k (Polynomial.aeval B p i k*z)
    rw [Polynomial.aeval_eq_sum_range]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,map_sum]
    rw [Finset.sum_comm (s:=Finset.univ)]
    refine Finset.sum_congr rfl fun j _=>?_
    have hh:= (hv j).first i (p.coeff j*z)
    change (l i) (((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^j) (W (p.coeff j*z)))=∑k,w k ((B^j) i k*(p.coeff j*z)) at hh
    rw [hh]
    exact Finset.sum_congr rfl fun k _=>by
      apply congrArg (w k)
      ac_rfl

theorem vanishing {B:Matrix J J (Store n)}
    (hi:Function.Injective (probes (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (b+1)))
    (hv:∀j:ℕ,Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^j).toAddMonoidHom.comp W)
      (transpose_action (B^j) w)) (p:Polynomial (Store n)) :
    evaluate W p=0 ↔ transpose_action (Polynomial.aeval B p) w=0:=by
  have h:=relation hv p
  constructor
  · intro he
    funext i
    apply AddMonoidHom.ext
    intro z
    have hh:=h.first i z
    rw [he,AddMonoidHom.zero_apply,map_zero] at hh
    exact hh.symm
  · intro he
    rw [he] at h
    exact h.empty hi

end ReciprocalSums.DescentCohomology.Radial
end

/-! The geometric θ clock on the original E. The kernel of
the switch from J to E costs at most one dyadic digit, uniformly in
the root conductor and the moving prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open PowerSeries Matrix ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves.Tower ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.WeilPairing.Clock ReciprocalSums.DescentCohomology.Bank
open scoped Classical Matrix
variable {K:Type} [Field K] [CharZero K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
   {a b c n e:ℕ} {J:Type}

variable {l:J→Dual.Char (Cell m D s v I F a b c)} {w:J→Dual.Char (Store n)} {W:Sender (Cell m D s v I F a b c) n}
  (hm:m≠0) (hl:m≠1) (hD:D= -1)

def clock (W:Sender (Cell m D s v I F a b c) n) (j:Dial n) : Bank.Row m :=
  fun g i=>dual hm hl hD (board W j g i)

theorem Reads.native (h:Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l W w) (he:Depth e W):
    Active ⊤ (fun g=>(s g:Dial n)) v (c+1) e (clock hm hl hD W) ∧
    (∀j σ,σ∈I→clock hm hl hD W j σ=0) ∧
    ∀j σ,clock hm hl hD W j (resGal F σ)=0:=by
  obtain ⟨hk,ht,hs,hI,hF,hr,hc⟩:=(Flows.of_step (W:=W) h.gap_action).active he
  refine ⟨⟨fun j g _=>⟨fun i hi=>?_,fun i=>?_⟩,fun j i g=>?_,
    fun j g _ f _=>?_,fun j g _=>?_⟩,fun j g hg=>?_,fun j g=>?_⟩
  · rw [clock,ht j g i hi,map_zero]
  · rw [clock,←map_nsmul,hk,map_zero]
  · exact (hs j i g).mono fun y hy=>congrArg (dual hm hl hD) hy
  · funext i
    rw [Pi.add_apply,add_comm]
    change dual hm hl hD (board W j (g*f) i)=_+
      ∑u∈Finset.range (c+1),(v g).choose u • ReciprocalSums.Selmer.act m g
        (dual hm hl hD (board W (j+(s g:Dial n)) f (i+u)))
    rw [hc,map_add,map_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _=>?_
    rw [map_nsmul]
    exact congrArg (fun x:ReciprocalSums.Selmer.Geom m=>(v g).choose u • x)
      (dual_action hm hl hD g (board W (j+(s g:Dial n)) f (i+u)))
  · funext i
    rw [clock,hr,map_neg];rfl
  · funext i
    rw [clock,hI _ _ hg,map_zero];rfl
  · funext i
    rw [clock,hF,map_zero];rfl

omit [CharZero K] in
theorem Reads.scale (h:Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l W w) (k:ℕ) : Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (k • W) (k • w) :=by
  refine ⟨fun z=>?_,fun i z=>?_⟩
  · change Artin.T (k • W z)=k • W (gap n*z)
    rw [map_nsmul,h.gap_action]
  · change l i (k • W z)=k • w i z
    rw [map_nsmul,h.first]

theorem Reads.reflects (h:Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l W w) (he:Depth e W) (k:ℕ)
    (h0:∀j g i,k • clock hm hl hD W j g i=0):
    ∀i z,(2*k) • w i z=0:=by
  have hk:Depth e ((2*k) • W):=by
    intro z
    change (2:ℕ)^e • ((2*k) • W z)=0
    rw [smul_comm,he z,smul_zero]
  have hz:∀j g i,board ((2*k) • W) j g i=0:=by
    intro j g i
    have hh:=congrArg (geo hm hl hD) (h0 j g i)
    rw [clock,map_nsmul,geo_dual,map_zero,←two_nsmul,←mul_smul,mul_comm] at hh
    exact hh
  have hs:=h.scale (2*k)
  have hg:=(Flows.of_step (W:=(2*k) • W) hs.gap_action).detect hk hz
  intro i z
  change ((2*k) • w) i z=0
  rw [←hs.first,hg,map_zero]

end ReciprocalSums.DescentCohomology.Radial
end

/-! A polynomial annihilator of the limiting matrix gives
an authentic geometric cochain with both clocks over the integral test
ring. No inversion on the finite Galois module occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves.Tower Matrix
open scoped Classical Matrix

private theorem roll_edges {M:Type} [AddCommMonoid M] (i j:ℕ) (f:ℕ→M)
    (hf:∀k,i<k∨j<k→f k=0):
    (∑k∈Finset.range (i+1),f k)=∑k∈Finset.range (j+1),f k :=by
  rcases le_total i j with h|h
  · exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun k _ hk=>
      hf k (Or.inl (by simp at hk;omega))
  · exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) (f:=f) fun k _ hk=>
      hf k (Or.inr (by simp at hk;omega))).symm


theorem roll {M R:Type} [AddCommGroup M] [CommRing R] (V:R→+M) (x z:R)
    {b:ℕ} (h:∀k,b<k→V (x^k*z)=0) (s:ℕ):
    (∑k∈Finset.range (b+1),s.choose k • V (x^k*z))=V ((1+x)^s*z):=by
  refine (roll_edges b s (fun k=>s.choose k • V (x^k*z)) ?_).trans ?_
  · intro k hk
    rcases hk with hk|hk
    · rw [h k hk,smul_zero]
    · rw [Nat.choose_eq_zero_of_lt hk,zero_smul]
  · rw [add_comm (1:R),add_pow,Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow,mul_one,←map_nsmul,nsmul_eq_mul]
    exact congrArg V (by ring)

variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
    {a b c n e:ℕ} {J:Type} {p:Polynomial (Store n)}


variable {l:J→Dual.Char (Cell m D s v I F a b c)} {w:J→Dual.Char (Store n)} {W:Sender (Cell m D s v I F a b c) n}

abbrev Shift (M:Type) [AddCommGroup M] {n:ℕ} (p:Polynomial (Store n)):=AdjoinRoot p→+M

structure Accord (P:Type) [AddCommGroup P] (T U:Module.End ℤ P) (e:ℕ)
    (p:Polynomial (Store n)) (G:Shift P p) : Prop where
  left : ∀z,T (G z)=G (AdjoinRoot.of p (gap n)*z)
  right : ∀z,U (G z)=G (AdjoinRoot.root p*z)
  torsion : ∀z,(2:ℕ)^e • G z=0

theorem acquire [Fintype J] [DecidableEq J] {B:Matrix J J (Store n)}
    (hi:Function.Injective (probes (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (b+1))) (hw:∀j,Depth e (w j))
    (hv:∀j:ℕ,Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l (((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^j).toAddMonoidHom.comp W)
      (transpose_action (B^j) w)) (hk:transpose_action (Polynomial.aeval B p) w=0):
    ∃G:Shift (Cell m D s v I F a b c) p,Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G ∧ Descent (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) W p G:=by
  have hh:∀z:Store n,decode (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) W (p*Polynomial.C z)=0:=by
    intro z
    rw [decode_scaled]
    exact DFunLike.congr_fun ((vanishing hi hv p).mpr hk) z
  obtain ⟨G,hG⟩:=descend hh
  have ht:Reads (n:=n) (P:=(Cell m D s v I F a b c)) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) l W w:=by
    have h0:=hv 0
    rw [pow_zero,pow_zero,transpose_1] at h0
    exact h0
  refine ⟨G,⟨hG.left (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (gap n) ?_,fun z=>(hG.step z).symm,hG.torsion _ (ht.depth hi hw)⟩,hG⟩
  exact fun j x=>(hv j).gap_action x

variable {G:Shift (Cell m D s v I F a b c) p}

def traceAt (G:Shift (Cell m D s v I F a b c) p) (g:Γ K):AdjoinRoot p→+ReciprocalSums.SelmerCompanions.Geom m D where
  toFun z:=(G z).val g 0 0
  map_zero':=by rw [map_zero];rfl
  map_add' x y:=by rw [map_add];rfl

theorem Accord.source (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G) (z:AdjoinRoot p):
    Flows (G.comp ((AddMonoidHom.mulRight z).comp (AdjoinRoot.of p).toAddMonoidHom)):=by
  apply Flows.of_step
  intro x
  change (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (G (AdjoinRoot.of p x*z))=G (AdjoinRoot.of p (gap n*x)*z)
  rw [h.left,map_mul (AdjoinRoot.of p),mul_assoc]

theorem Accord.aread (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G) (z:AdjoinRoot p) (g:Γ K) (k:ℕ):
    traceAt G g (AdjoinRoot.root p^k*z)=(G z).val g 0 k:=by
  have hU (i:ℕ) : ((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^i) (G z)=G (AdjoinRoot.root p^i*z):=by
    induction i with
    | zero=>simp
    | succ i hi=>rw [pow_succ',mul_apply_eq_comp,hi,h.right,pow_succ',mul_assoc]
  change (G _).val g 0 0=_
  rw [←hU,u_power,zero_add]

def phase (p:Polynomial (Store n)) (s v:Γ K→ℕ) (g:Γ K):AdjoinRoot p:=
  (1+AdjoinRoot.root p)^(v g)*AdjoinRoot.of p (zeta n^(s g))

theorem Accord.rule (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G) (g f:Γ K) (x:AdjoinRoot p):
    traceAt G (g*f) x=traceAt G g x+ReciprocalSums.SelmerCompanions.act m D g (traceAt G f (phase p s v g*x)):=by
  have hy:=(h.source x).cross g f 0 1
  change (G (AdjoinRoot.of p 1*x)).val (g*f) 0 0=(G (AdjoinRoot.of p 1*x)).val g 0 0+
    ∑i∈Finset.range (c+1),(v g).choose i • ReciprocalSums.SelmerCompanions.act m D g
      ((G (AdjoinRoot.of p (zeta n^(s g)*1)*x)).val f 0 (0+i)) at hy
  simp only [map_one,one_mul,mul_one,zero_add] at hy
  let y:=AdjoinRoot.of p (zeta n^(s g))*x
  have hz (k:ℕ) (hk:c<k) : traceAt G f (AdjoinRoot.root p^k*y)=0:=by
    rw [h.aread]
    exact (G y).property.2.1 f 0 k (Or.inr hk)
  have ht:=roll (traceAt G f) (AdjoinRoot.root p) y hz (v g)
  simp only [h.aread] at ht
  change (G x).val (g*f) 0 0=(G x).val g 0 0+(ReciprocalSums.SelmerCompanions.actHom m D g) (traceAt G f _)
  rw [hy,phase,mul_assoc,←ht,map_sum]
  exact congrArg ((G x).val g 0 0 + ·) (Finset.sum_congr rfl fun i _=>
    (map_nsmul (ReciprocalSums.SelmerCompanions.actHom m D g) _ _).symm)

theorem Accord.zero (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G)
    (hz:∀g z, traceAt G g z=0):G=0:=by
  apply AddMonoidHom.ext
  intro z
  apply Subtype.ext
  funext g i j
  have hT (k:ℕ): ((Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^k) (G z)=G ((AdjoinRoot.of p (gap n))^k*z):=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ',mul_apply_eq_comp,ih,h.left,pow_succ',mul_assoc]
  have hh:=hz g (AdjoinRoot.root p^j*((AdjoinRoot.of p (gap n))^i*z))
  rw [h.aread,←hT,t_power,zero_add] at hh
  exact hh

end ReciprocalSums.DescentCohomology.Radial
end
