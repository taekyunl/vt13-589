// Residual weight-two edge counts (mod 2 and mod 3), simultaneous
// trit loss at weight three. The entry stores two mandatory minima.
namespace budget {
struct Rec{unsigned char pairs,all;};
Rec lut[7][7][12][6][12][8][4];
void init(){
 for(int E=0;E<=6;E++)for(int a=0;a<=6;a++)for(int R=a;R<=11;R++)
 for(int g=0;g<=5;g++)for(int m=0;m<=2*g;m++)for(int d=0;d<=7;d++)for(int need=0;need<=3;need++){
   int minK=255,minTotal=255;
   for(int h=0;h<=E;h++)for(int c=0;c<=min(E-h,R);c++){
     if((E-h-c)%3||h+g<m||c+h<g)continue;
     int l=max({0,R-c-a,need-h});
     if(c+l>R)continue;
     int q=max(0,(d-(E-h+c)+1)/2);
     minK=min(minK,h+l);minTotal=min(minTotal,h+l+q);
   }
   lut[E][a][R][g][m][d][need]={(unsigned char)minK,(unsigned char)minTotal};
 }
}
}

