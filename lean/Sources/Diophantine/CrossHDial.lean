import DotsCrossHDescent

/-! Read the actual strict two-direction cell at the origin, before any change of curve. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Radial
open AstraSelmer (Γ resGal)
open DotsLift.CrossPrime.Triad.Artin
open DotsCT.Dual
open Matrix
open scoped Classical Matrix
open DotsCT.Pass DotsCT.Movement
open DotsCT.Radial (Reads Sender Depth transpose_action Shift Accord gap zeta sweep roll phase)
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
    {a b c n e:ℕ} {J:Type} {p:Polynomial (Store n)}
private def displace (m D:K) (σ:Γ K) : Geom m D →+ Geom m D where
  toFun := Artin.act m D σ
  map_zero' := Artin.act_zero σ
  map_add' := Artin.act_add σ

variable {W:Sender (Cell m D s v I F a b c) n}
def rowSpot (W:Sender (Cell m D s v I F a b c) n) (σ:Γ K) (i j:ℕ):Store n→+Geom m D where
  toFun z:=(W z).val σ i j
  map_zero':=by rw [map_zero];rfl
  map_add' x y:=by rw [map_add];rfl

structure Flows (W:Sender (Cell m D s v I F a b c) n) : Prop where
  shifts : ∀z:Store n,∀k:ℕ, (Artin.T^k) (W z)=W (gap n^k*z)

theorem Flows.of_step (h:∀z:Store n,Artin.T (W z)=W (gap n*z)):Flows W:=by
  constructor
  intro z k
  induction k with
  | zero=>simp
  | succ k ih=>rw [pow_succ',mul_apply_eq_comp,ih,h,pow_succ',mul_assoc]

theorem Flows.cross (h:Flows W) (σ τ:Γ K) (i:ℕ) (z:Store n) :
    (W z).val (σ*τ) 0 i=(W z).val σ 0 i+
      ∑u∈Finset.range (c+1),(v σ).choose u •
        Artin.act m D σ ((W (zeta n^(s σ)*z)).val τ 0 (i+u)) :=by
  rw [(W z).property.2.2.2.2.2 σ τ,Pi.add_apply,Pi.add_apply,wave_apply]
  congr 1
  simp only [Finset.smul_sum,Nat.zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _=>?_
  let V:Store n→+Geom m D:=
    (v σ).choose u • ((displace m D σ).comp (rowSpot W τ 0 (i+u)))
  have hv (k:ℕ): V (gap n^k*z)=(v σ).choose u • Artin.act m D σ ((W z).val τ k (i+u)):=by
    change (v σ).choose u • Artin.act m D σ ((W (gap n^k*z)).val τ 0 (i+u))=_
    rw [←h.shifts,t_power,zero_add]
  have hz (k:ℕ) (hk:b<k) : V (gap n^k*z)=0:=by
    rw [hv,(W z).property.2.1 τ k _ (Or.inl hk),Artin.act_zero]
    exact smul_zero _
  refine Eq.trans ?_ (sweep V z hz (s σ))
  exact Finset.sum_congr rfl fun k _=>by rw [hv]

variable {G:Shift (Cell m D s v I F a b c) p}

def traceAt (G:Shift (Cell m D s v I F a b c) p) (g:Γ K):AdjoinRoot p→+Geom m D where
  toFun z:=(G z).val g 0 0
  map_zero':=by rw [map_zero];rfl
  map_add' x y:=by rw [map_add];rfl

theorem tracked_source (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G) (z:AdjoinRoot p):
    Flows (G.comp ((AddMonoidHom.mulRight z).comp (AdjoinRoot.of p).toAddMonoidHom)):=by
  apply Flows.of_step
  intro x
  change (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (G (AdjoinRoot.of p x*z))=G (AdjoinRoot.of p (gap n*x)*z)
  rw [h.left,map_mul (AdjoinRoot.of p),mul_assoc]

theorem tracked_aread (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G) (z:AdjoinRoot p) (g:Γ K) (k:ℕ):
    traceAt G g (AdjoinRoot.root p^k*z)=(G z).val g 0 k:=by
  have hU (i:ℕ) : ((Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c))^i) (G z)=G (AdjoinRoot.root p^i*z):=by
    induction i with
    | zero=>simp
    | succ i hi=>rw [pow_succ',mul_apply_eq_comp,hi,h.right,pow_succ',mul_assoc]
  change (G _).val g 0 0=_
  rw [←hU,u_power,zero_add]

theorem tracked_rule (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G) (g f:Γ K) (x:AdjoinRoot p):
    traceAt G (g*f) x=traceAt G g x+Artin.act m D g (traceAt G f (phase p s v g*x)):=by
  have hy:=(tracked_source h x).cross g f 0 1
  change (G (AdjoinRoot.of p 1*x)).val (g*f) 0 0=(G (AdjoinRoot.of p 1*x)).val g 0 0+
    ∑i∈Finset.range (c+1),(v g).choose i • Artin.act m D g
      ((G (AdjoinRoot.of p (zeta n^(s g)*1)*x)).val f 0 (0+i)) at hy
  simp only [map_one,one_mul,mul_one,zero_add] at hy
  let y:=AdjoinRoot.of p (zeta n^(s g))*x
  have hz (k:ℕ) (hk:c<k) : traceAt G f (AdjoinRoot.root p^k*y)=0:=by
    rw [tracked_aread h]
    exact (G y).property.2.1 f 0 k (Or.inr hk)
  have ht:=roll (traceAt G f) (AdjoinRoot.root p) y hz (v g)
  simp only [tracked_aread h] at ht
  change (G x).val (g*f) 0 0=(G x).val g 0 0+(displace m D g) (traceAt G f _)
  rw [hy,phase,mul_assoc,←ht,map_sum]
  exact congrArg ((G x).val g 0 0 + ·) (Finset.sum_congr rfl fun i _=>
    (map_nsmul (displace m D g) _ _).symm)

theorem tracked_zero (h:Accord (Cell m D s v I F a b c) (Artin.T (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) (Artin.U (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=c)) e p G)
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
  rw [tracked_aread h,←hT,t_power,zero_add] at hh
  exact hh


end DotsLift.CrossPrime.Triad.Radial

#print axioms DotsLift.CrossPrime.Triad.Radial.Flows.cross
#print axioms DotsLift.CrossPrime.Triad.Radial.tracked_source
#print axioms DotsLift.CrossPrime.Triad.Radial.tracked_aread
#print axioms DotsLift.CrossPrime.Triad.Radial.tracked_rule
#print axioms DotsLift.CrossPrime.Triad.Radial.tracked_zero
end
