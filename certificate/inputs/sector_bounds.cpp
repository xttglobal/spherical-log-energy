#include "interval_jet.hpp"
#include "constants.hpp"
#include <flint/arb.h>
#include <flint/arb_hypgeom.h>
#include <chrono>
#include <csignal>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

constexpr int TERMS=12,ORDER=96;
struct Node{I x,w;std::array<I,TERMS>co,si;};
std::vector<Node>nodes;
I from_arb(const arb_t x){mpfr_t l,h;mpfr_init2(l,80);mpfr_init2(h,80);arb_get_interval_mpfr(l,h,x);
    I a(mpfr_get_d(l,MPFR_RNDD),mpfr_get_d(h,MPFR_RNDU));mpfr_clear(l);mpfr_clear(h);return a;}
void init_nodes(){
    arb_t x,w,p,arg,c,s;arb_init(x);arb_init(w);arb_init(p);arb_init(arg);arb_init(c);arb_init(s);arb_const_pi(p,100);
    for(int j=0;j<ORDER;j++){
        arb_hypgeom_legendre_p_ui_root(x,w,ORDER,j,100);Node row;row.x=from_arb(x);row.w=from_arb(w);
        for(int k=0;k<TERMS;k++){arb_mul(arg,x,p,100);arb_mul_ui(arg,arg,k+1,100);arb_sin_cos(s,c,arg,100);row.co[k]=from_arb(c);row.si[k]=from_arb(s);}
        nodes.push_back(row);
    }
    arb_clear(x);arb_clear(w);arb_clear(p);arb_clear(arg);arb_clear(c);arb_clear(s);
}
template<class T,size_t L>T poly(const std::array<I,L>&c,T x){T y(c.back());for(int j=L-2;j>=0;j--)y=y*x+c[j];return y;}
template<class T,size_t L>T dpoly(const std::array<I,L>&c,T x){T y(I(L-1)*c.back());for(int j=L-2;j>=1;j--)y=y*x+I(j)*c[j];return y;}
I normalizer(){I c=poly(cc,r2-d2);return c*poly(sc,sq(c));}
const I norm=normalizer();
template<int K>J<K> integrand(const J<K>&d,const J<K>&mid,const J<K>&half,const Node&node){
    using T=J<K>;
    T theta=mid+half*node.x,ct=cos(theta),tn=sin(theta)/ct,s=sq(d/ct),ls=log(s)/I(2);
    T cv=poly(cc,s-d2),cs=dpoly(cc,s-d2),sv=poly(sc,sq(cv)),ss=dpoly(sc,sq(cv));
    T f=-log(cv*sv/norm)+pi*(s-r2);
    T fs=pi-cs*(inv(cv)+I(2)*cv*ss/sv);
    T q=-ls+pi*s/I(2),amp=I(6)*half/pi,amplitude=sq(amp);
    std::array<T,TERMS+1>D,E;T sum(0),nsum(0),sinesum(0),r6=powi(s,3),power=r6;
    for(int k=0;k<TERMS;k++){
        int n=6*(k+1);I sign(k%2?-1:1);sign=-sign;
        T rn=power*harmonic[k],ang=sign+amplitude*(node.co[k]-sign);
        D[k+1]=rn*ang;E[k+1]=-amp*I(n)*rn*node.si[k];
        sum=sum+D[k+1];nsum=nsum+I(n)*D[k+1];sinesum=sinesum+I(n)*rn*node.si[k];power=power*r6;
    }
    D[0]=f-q-C-sum;
    E[0]=(I(2)*s*fs+I(1)-pi*s-nsum-I(2)*D[0])*tn+amp*sinesum;
    T energy(0);
    for(int i=0;i<=TERMS;i++)for(int j=0;j<=i;j++){
        int p=i?6*i:2,r=j?6*j:2;
        energy=energy+I(i==j?1:2)*(I(p*r)*D[i]*D[j]+E[i]*E[j])/I(p+r);
    }
    // Algebraically combine the q coupling with the radial background.
    T radial=pi*sq(s)/I(8)-s/I(2)+ls/(I(2)*pi);
    return radial-f*(s-inv(pi))-energy/(I(2)*pi)-alpha*s/I(2)-beta;
}
template<int K>J<K> evaluate(const std::array<I,3>&box){
    using T=J<K>;
    T d=K==1?T(box[0]):T::variable(box[0],0),m=K==1?T(box[1]):T::variable(box[1],1),w=K==1?T(box[2]):T::variable(box[2],2),sum(0);
    for(const auto&node:nodes)sum=sum+node.w*integrand(d,m,w,node);
    return w*sum-sector_gamma;
}
bool empty(const std::array<I,3>&b){
    I total=b[1]+b[2];
    if(total.l>1.11)return true;
    I theta(total.l,std::min(1.11,total.h));
    if((sq(b[0])-r2*sq(cos(theta))).l>0)return true;
    I diff=b[1]-b[2];if(diff.l>=-1.49&&diff.h<=1.49&&
        (sq(b[0])-sigma2*(I(1)+sin(diff))/I(2)).h<0)return true;
    return false;
}
bool inside_local(const std::array<I,3>&b){
    I refd=sqrt(d2),refw=pi/I(6);constexpr double r=.0005;
    return b[0].l>=up(refd.h-r)&&b[0].h<=dn(refd.l+r)&&b[1].l>=-r&&b[1].h<=r&&
        b[2].l>=up(refw.h-r)&&b[2].h<=dn(refw.l+r);
}
void write_box(std::ostream&out,const std::array<I,3>&b){
    out<<std::hexfloat;for(int j=0;j<3;j++){if(j)out<<' ';out<<b[j].l<<' '<<b[j].h;}
}
volatile std::sig_atomic_t stop_requested=0;
void stop_handler(int){stop_requested=1;}
void print(I a){std::cout<<'['<<a.l<<','<<a.h<<']';}
I quadratic_lower(const J<10>&centre,const std::array<I,6>&H,const double*radius){
    const I scale[]={I(.1),I(1),I(1)};I result=centre.a[0];
    for(int i=0;i<3;i++){
        I diagonal=H[hind[i][i]-4];
        for(int j=0;j<3;j++)if(j!=i)diagonal=diagonal-I(abshi(H[hind[i][j]-4]))*scale[j]/scale[i];
        I lambda(diagonal.l),g(abshi(centre.a[i+1])),r(radius[i]);
        if(lambda.l>0&&g.h<=(lambda*r).h)result=result-sq(g)/(I(2)*lambda);
        else result=result-g*r+lambda*sq(r)/I(2);
    }
    return result;
}
double replay_bound(char kind,const std::array<I,3>&b){
    if(kind=='V')return evaluate<1>(b).a[0].l;
    std::array<I,3>centre;double radius[3];
    for(int j=0;j<3;j++){double c=b[j].l+(b[j].h-b[j].l)/2;centre[j]=I(c);radius[j]=up(std::max(c-b[j].l,b[j].h-c));}
    if(kind=='M'){
        auto g=evaluate<4>(b);I low=evaluate<1>(centre).a[0];
        for(int j=0;j<3;j++)low=low-I(abshi(g.a[j+1]))*I(radius[j]);return low.l;
    }
    auto hc=evaluate<10>(centre);std::array<I,6>H;
    if(kind=='Q'){auto hb=evaluate<10>(b);for(int k=0;k<6;k++)H[k]=hb.a[k+4];}
    else if(kind=='T'){
        auto third=evaluate<20>(b);
        for(int k=0;k<6;k++){
            I error(0);
            for(int j=0;j<3;j++){
                std::array<int,3>index={hx[k],hy[k],j};std::sort(index.begin(),index.end());
                for(int l=0;l<10;l++)if(index[0]==tx[l]&&index[1]==ty[l]&&index[2]==tz[l])error=error+I(radius[j])*I(abshi(third.a[l+10]));
            }
            H[k]=hc.a[k+4]+I(-error.h,error.h);
        }
    }else throw std::runtime_error("unknown replay bound");
    return quadratic_lower(hc,H,radius).l;
}
int main(int argc,char**argv){
    std::cout<<std::setprecision(17);init_nodes();std::string mode=argc>1?argv[1]:"point";
    I refd=sqrt(d2),refw=pi/I(6);
    if(mode=="replay"){
        if(argc!=4)throw std::runtime_error("replay needs a steps file and output JSON");
        std::ifstream input(argv[2]);if(!input)throw std::runtime_error("missing steps file");
        std::string kind,values[7];int axis;long checked=0,total=0;double minimum=INFINITY;
        while(input>>kind){
            for(int j=0;j<7;j++)if(!(input>>values[j]))throw std::runtime_error("truncated replay row");
            if(!(input>>axis)||kind.size()!=1)throw std::runtime_error("invalid replay row");
            std::array<I,3>b={I(std::stod(values[0]),std::stod(values[1])),I(std::stod(values[2]),std::stod(values[3])),I(std::stod(values[4]),std::stod(values[5]))};
            char k=kind[0];total++;
            if(k=='P'){if(!empty(b))throw std::runtime_error("unverified exclusion");}
            else if(k=='L'){if(!inside_local(b))throw std::runtime_error("unverified local containment");}
            else if(k=='S'){}
            else{
                double lower=replay_bound(k,b);if(!(lower>1e-10))throw std::runtime_error("numerical leaf did not replay");
                minimum=std::min(minimum,lower);checked++;
            }
        }
        std::ofstream out(argv[3]);out<<std::setprecision(17)<<"{\"status\":\"PASS_NUMERICAL_LEAVES\",\"rows\":"<<total
            <<",\"positive_leaves\":"<<checked<<",\"minimum_replayed_lower\":"<<(checked?minimum:0)<<"}\n";
        std::cout<<"replayed "<<checked<<" positive leaves\n";return 0;
    }
    if(mode=="selftest"){
        using V=J<20>;V x=V::variable(I(1)/I(3),0),y=V::variable(I(1)/I(5),1),z=V::variable(I(1)/I(10),2);
        V f=sq(x)*y+sin(z)+log(x+y)+inv(V(1)+z*x);
        std::cout<<"{\"jet\":[";for(int k=0;k<20;k++){if(k)std::cout<<',';print(f.a[k]);}std::cout<<"]}\n";return 0;
    }
    if(mode=="at"){
        if(argc!=5)throw std::runtime_error("at needs d, midpoint, half-angle");
        auto value=evaluate<4>({I(std::stod(argv[2])),I(std::stod(argv[3])),I(std::stod(argv[4]))});
        std::cout<<"{\"jet\":[";for(int k=0;k<4;k++){if(k)std::cout<<',';print(value.a[k]);}std::cout<<"]}\n";return 0;
    }
    if(mode=="third"){
        double radius=argc>2?std::stod(argv[2]):0.001;
        std::array<I,3>b={I(dn(refd.l-radius),up(refd.h+radius)),I(-radius,radius),I(dn(refw.l-radius),up(refw.h+radius))};
        auto wide=evaluate<20>(b);auto centre=evaluate<10>({refd,I(0),refw});
        std::array<I,6>H;
        for(int k=0;k<6;k++){
            I error(0);
            for(int j=0;j<3;j++){
                std::array<int,3>index={hx[k],hy[k],j};std::sort(index.begin(),index.end());
                for(int l=0;l<10;l++)if(index[0]==tx[l]&&index[1]==ty[l]&&index[2]==tz[l])error=error+I(radius)*I(abshi(wide.a[l+10]));
            }
            H[k]=centre.a[k+4]+I(-error.h,error.h);
        }
        I p1=H[0],p2=H[3]-sq(H[1])/p1,p3;
        if(p2.l>0)p3=H[5]-sq(H[2])/p1-sq(H[4]-H[1]*H[2]/p1)/p2;
        else p3=I(-INFINITY,INFINITY);
        std::cout<<"{\"scope\":\"finite Gauss functional only\",\"radius\":"<<radius<<",\"hessian\":[";
        for(int k=0;k<6;k++){if(k)std::cout<<',';print(H[k]);}
        std::cout<<"],\"pivots\":[";print(p1);std::cout<<',';print(p2);std::cout<<',';print(p3);std::cout<<"]}\n";return 0;
    }
    if(mode=="point"||mode=="local"){
        double radius=argc>2?std::stod(argv[2]):0;
        std::array<I,3>b={I(dn(refd.l-radius),up(refd.h+radius)),I(-radius,radius),I(dn(refw.l-radius),up(refw.h+radius))};
        auto v=evaluate<10>(b);
        std::cout<<"{\"scope\":\"finite Gauss functional only\",\"radius\":"<<radius<<",\"jet\":[";
        for(int k=0;k<10;k++){if(k)std::cout<<',';print(v.a[k]);}std::cout<<"]}\n";return 0;
    }
    // Every processed box is recorded, including all accepted leaves.
    long maximum=argc>2?std::stol(argv[2]):1000;double seconds=argc>3?std::stod(argv[3]):500;
    std::string prefix=argc>4?argv[4]:"cover";
    std::vector<std::array<I,3>>queue;
    if(argc>5){
        std::ifstream input(argv[5]);std::string values[6];
        while(input>>values[0]){
            for(int j=1;j<6;j++)if(!(input>>values[j]))throw std::runtime_error("incomplete checkpoint");
            queue.push_back({I(std::stod(values[0]),std::stod(values[1])),I(std::stod(values[2]),std::stod(values[3])),I(std::stod(values[4]),std::stod(values[5]))});
        }
        if(queue.empty())throw std::runtime_error("empty or missing checkpoint");
    }else queue.push_back({I(sqrt(sigma2).l/2,sqrt(r2).h),I(0,1.11),I(0,1.11)});
    std::ofstream roots(prefix+".roots");
    for(const auto&b:queue){write_box(roots,b);roots<<'\n';}roots.close();
    std::ofstream trace(prefix+".steps");
    if(!trace)throw std::runtime_error("cannot open partition trace");
    auto record=[&](char kind,const std::array<I,3>&b,double evidence=0,int axis=-1){
        trace<<kind<<' ';write_box(trace,b);trace<<' '<<evidence<<' '<<axis<<'\n';
    };
    std::signal(SIGTERM,stop_handler);std::signal(SIGINT,stop_handler);
    long examined=0,proved=0,pruned=0,local=0;double lowest=INFINITY;
    auto start=std::chrono::steady_clock::now();
    auto checkpoint=[&](bool terminal){
        trace.flush();
        std::ofstream pending(prefix+".boxes");for(const auto&b:queue){write_box(pending,b);pending<<'\n';}
        std::ofstream report(prefix+".json");
        report<<std::setprecision(17)<<"{\"status\":\""<<(terminal?(queue.empty()?"COVERED_FINITE_FUNCTION":"INCOMPLETE"):"RUNNING")
            <<"\",\"examined\":"<<examined<<",\"proved_finite_function\":"<<proved<<",\"pruned\":"<<pruned
            <<",\"local_leaves\":"<<local<<",\"pending\":"<<queue.size()<<",\"full_domain_start\":"<<(argc>5?"false":"true")
            <<",\"seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"}\n";
    };
    checkpoint(false);
    while(!queue.empty()&&examined<maximum&&!stop_requested){
        if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>seconds)break;
        auto b=queue.back();queue.pop_back();examined++;
        if(empty(b)){pruned++;record('P',b);continue;}
        if(inside_local(b)){local++;record('L',b);continue;}
        bool accepted=false;double accepted_lower=0;char method='?';
        try{
            auto g=evaluate<4>(b);
            if(g.a[0].l>1e-10){accepted=true;accepted_lower=g.a[0].l;method='V';}
            else{
                std::array<I,3>centre;double radius[3];
                for(int j=0;j<3;j++){double c=b[j].l+(b[j].h-b[j].l)/2;centre[j]=I(c);radius[j]=up(std::max(c-b[j].l,b[j].h-c));}
                auto v=evaluate<1>(centre);I lower=v.a[0];
                for(int j=0;j<3;j++)lower=lower-I(abshi(g.a[j+1]))*I(radius[j]);
                if(lower.l>1e-10){accepted=true;accepted_lower=lower.l;method='M';}
                if(!accepted&&std::max({radius[0],radius[1],radius[2]})<.05){
                    auto hc=evaluate<10>(centre),hb=evaluate<10>(b);std::array<I,6>H;
                    for(int k=0;k<6;k++)H[k]=hb.a[k+4];
                    I lower2=quadratic_lower(hc,H,radius);
                    if(lower2.l>1e-10){accepted=true;accepted_lower=lower2.l;method='Q';}
                    if(!accepted&&std::abs(centre[0].l-refd.l)<.03&&centre[1].l<.03&&std::abs(centre[2].l-refw.l)<.03){
                        auto third=evaluate<20>(b);
                        for(int k=0;k<6;k++){
                            I error(0);
                            for(int j=0;j<3;j++){
                                std::array<int,3>index={hx[k],hy[k],j};std::sort(index.begin(),index.end());
                                for(int l=0;l<10;l++)if(index[0]==tx[l]&&index[1]==ty[l]&&index[2]==tz[l])error=error+I(radius[j])*I(abshi(third.a[l+10]));
                            }
                            H[k]=hc.a[k+4]+I(-error.h,error.h);
                        }
                        I lower3=quadratic_lower(hc,H,radius);
                        if(lower3.l>1e-10){accepted=true;accepted_lower=lower3.l;method='T';}
                    }
                }
            }
        }catch(const std::runtime_error&){}
        if(accepted){proved++;lowest=std::min(lowest,accepted_lower);record(method,b,accepted_lower);continue;}
        double scales[]={10,1,1};
        int axis=0;for(int j=1;j<3;j++)if(scales[j]*(b[j].h-b[j].l)>scales[axis]*(b[axis].h-b[axis].l))axis=j;
        double midpoint=b[axis].l+(b[axis].h-b[axis].l)/2;
        if(midpoint==b[axis].l||midpoint==b[axis].h)throw std::runtime_error("box exhausted floating-point resolution");
        record('S',b,midpoint,axis);
        auto left=b,right=b;left[axis].h=midpoint;right[axis].l=midpoint;queue.push_back(right);queue.push_back(left);
        if(examined%100==0){checkpoint(false);std::cout<<"examined "<<examined<<" proved "<<proved<<" pruned "<<pruned<<" pending "<<queue.size()<<std::endl;}
    }
    checkpoint(true);
    std::cout<<"cover run completed; pending "<<queue.size()<<std::endl;
}
