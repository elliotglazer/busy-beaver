// Gate ordering and local phrase selection for the no-DC Reinhardt emitter.
// Adapted from the local Hunt search. Only the winning recipe enters verification.
import java.io.*;
import java.util.*;
public class Joint {
 static Random rand=new Random(737032);
 static int G,N,F;
 static String[] fixed, dictionary;
 static String[][] gate;
 static HashMap<String,Integer> index;
 static int[] idmap=new int[300], score=new int[3000], pred=new int[3000], use, touched;
 static int[][][] trie;
 static final int MAXLEN=17;
 static String[] load(BufferedReader r)throws Exception{
    int n=Integer.parseInt(r.readLine()); String[] a=new String[n];
    for(int i=0;i<n;i++){
       StringBuilder b=new StringBuilder();
       for(String s:r.readLine().trim().split(" "))b.append((char)Integer.parseInt(s));
       a[i]=b.toString();
    }
    return a;
 }
 static class Parse {
    int[][] arcs;
    int[] choices;
    Parse(String st,int self){
       int n=st.length(); arcs=new int[n+1][];
       int[] c=new int[2*n*MAXLEN];int nc=0;
       int[] buf=new int[MAXLEN*2];
       for(int end=1;end<=n;end++){
          int t=0,q=0;
          for(int k=end-1;k>=0 && k>=end-MAXLEN;k--){
             q=trie[q][0][idmap[st.charAt(k)]];
             if(q==0) break;
             int v=trie[q][1][0];
             if(v>=0&&v!=self){
                buf[t++]=v;buf[t++]=k;
                if(v>=F) c[nc++]=v;
             }
          }
          arcs[end]=Arrays.copyOf(buf,t);
       }
       choices=Arrays.copyOf(c,nc);
    }
    int value(boolean[] selected){
       score[0]=-1;
       for(int i=1;i<arcs.length;i++){
          int best=99999,bestid=-1;
          int[] a=arcs[i];
          for(int k=a.length-2;k>=0;k-=2){
             int v=a[k],b=score[a[k+1]];
             if(selected[v]&&b<best){best=b;bestid=v;}
          }
          score[i]=best+1;pred[i]=bestid;
       }
       for(int i=arcs.length-1;i>0;){
          int v=pred[i];use[v]++;i-=dictionary[v].length();
       }
       return score[arcs.length-1];
    }
 }
 static Parse extra;
 static Parse[] parsed;
 static class Layout {
    int[] order=new int[G],which=new int[G]; Parse main;
    public Layout(){for(int i=0;i<G;i++)order[i]=i;}
    public Layout(Layout other){ order=other.order.clone();which=other.which.clone(); }
    public String source(){
       StringBuilder sb=new StringBuilder(fixed[0]);
       for(int i:order)sb.append(gate[i][which[i]]);
       return sb.append(fixed[1]).toString();
    }
    public void randomize(){
       for(int i=0;i<G;i++){int a=rand.nextInt(i+1);int t=order[a];order[a]=order[i];order[i]=t;which[i]=rand.nextInt(gate[i].length);}
    }
    public void change(){
       int a=rand.nextInt(G),b=rand.nextInt(G-1);if(b>=a)b++;
       if(rand.nextInt(5)<3){
          if(rand.nextBoolean()){
             int t=order[a];order[a]=order[b];order[b]=t;
          }else{
             int t=order[a];if(a<b)System.arraycopy(order,a+1,order,a,b-a);else System.arraycopy(order,b,order,b+1,a-b);order[b]=t;
          }
       } else which[a]=(which[a]+1+rand.nextInt(Math.max(1,gate[a].length-1)))%gate[a].length;
    }
 }
 static class State {
    Layout layout;
    boolean[] selected;
    int[] active;
    int size;
    double energy;
    State(Layout layout,boolean[] selected){
       this.layout=layout;this.selected=selected;
       active=new int[300];size=0;
    }
    State(State b){this(b.layout,b.selected.clone());}
    void eval(){
       Arrays.fill(use,0);
       int value=layout.main.value(selected)+extra.value(selected);
       size=0;
       for(int i=N-1;i>=F;i--)if(selected[i]){
          if(use[i]==0){selected[i]=false;continue;}
          value+=parsed[i].value(selected);
          active[size++]=i;
       }
       energy=value+size*0.001;
    }
    void mutate(State b){
       int times=1+(rand.nextInt(4)==0?rand.nextInt(4)+1:0);
       for(int j=0;j<times;j++){
          if(rand.nextInt(20)==0){
             Layout l=new Layout(layout); l.change();l.main=new Parse(l.source(),-1);layout=l;
          }else{
             int[] cand=rand.nextInt(15)==0?extra.choices:layout.main.choices;
             int id=rand.nextInt(5)==0&&b.size>0?b.active[rand.nextInt(b.size)]:cand[rand.nextInt(cand.length)];
             selected[id]=!selected[id];
          }
       }
    }
    void save(String name)throws Exception{
       try(PrintWriter f=new PrintWriter(name)){
          for(int v:layout.order)f.print(v+" ");f.println();
          for(int v:layout.which)f.print(v+" ");f.println();
          for(int i=F;i<N;i++)if(selected[i]){
             for(char c:dictionary[i].toCharArray())f.print((int)c+" ");
             f.println();
          }
       }
    }
 }
 static void countWords(String word,Map<String,Integer> count){
    for(int i=0;i<word.length();i++)
      for(int j=i+2;j<=Math.min(word.length(),i+MAXLEN);j++)
         count.merge(word.substring(i,j),1,Integer::sum);
 }
 public static void main(String[]args)throws Exception{
    String root=args[0]+"/";
    double time=Double.parseDouble(args[1]);
    if(args.length>2)rand.setSeed(Long.parseLong(args[2]));
    BufferedReader r=new BufferedReader(new FileReader(root+"input"));
    G=Integer.parseInt(r.readLine());
    fixed=load(r);String[] free=load(r), init=load(r);
    gate=new String[G][];for(int i=0;i<G;i++)gate[i]=load(r);
    HashSet<String> vocab=new HashSet<>(Arrays.asList(init));
    for(int trial=0;trial<=120;trial++){
       Layout l=new Layout(); if(trial>0)l.randomize();
       Map<String,Integer> count=new HashMap<>();
       countWords(l.source(),count);countWords(fixed[2],count);
       for(var e:count.entrySet())if(e.getValue()>1)vocab.add(e.getKey());
    }
    vocab.removeAll(Arrays.asList(free));
    ArrayList<String> alternatives=new ArrayList<>(vocab);
    alternatives.sort(Comparator.comparingInt(String::length).thenComparing(String::compareTo));
    ArrayList<String> all=new ArrayList<>(Arrays.asList(free));F=all.size();all.addAll(alternatives);
    dictionary=all.toArray(new String[0]);N=dictionary.length;
    int alphabet=1;for(String s:dictionary)for(char c:s.toCharArray())if(idmap[c]==0)idmap[c]=alphabet++;
    use=new int[N];trie=new int[N*MAXLEN+1][][];
    trie[0]=new int[][]{new int[alphabet],{-1}};int next=1;
    index=new HashMap<>();for(int i=0;i<N;i++){
       String s=dictionary[i];index.put(s,i);
       int q=0;
       for(int j=s.length()-1;j>=0;j--){
          int c=idmap[s.charAt(j)];
          if(trie[q][0][c]==0){trie[q][0][c]=next;trie[next++]=new int[][]{new int[alphabet],{-1}};}
          q=trie[q][0][c];
       }
       trie[q][1][0]=i;
    }
    parsed=new Parse[N];for(int i=F;i<N;i++)parsed[i]=new Parse(dictionary[i],i);
    extra=new Parse(fixed[2],-1);
    boolean[] start=new boolean[N];Arrays.fill(start,0,F,true);
    for(String s:init)start[index.get(s)]=true;
    Layout l=new Layout();l.main=new Parse(l.source(),-1);
    State initState=new State(l,start.clone());initState.eval();
    System.out.println("vocabulary "+N+" initial "+initState.energy);
    State best=initState;best.save(root+"sol"+(int)best.energy+".txt");
    long t=System.nanoTime();int step=0;
    while(true){
       double elapsed=(System.nanoTime()-t)*1e-9;
       if(elapsed>time){System.out.println("finished "+step+" evaluations");break;}
       State cur=best;
       if(rand.nextInt(3)==0){
          Layout m=new Layout();m.randomize();m.main=new Parse(m.source(),-1);
          cur=new State(m,start.clone());cur.eval();
       }
       int total=24000;
       double temp0=new double[]{0.35,0.55,0.75,1.0}[rand.nextInt(4)];
       for(int i=0;i<total;i++){
          State trial=new State(cur);trial.mutate(cur);trial.eval();step++;
          double temp=temp0*(1-i/(double)total);
          if(trial.energy<=cur.energy||rand.nextDouble()<Math.exp((cur.energy-trial.energy)/temp)){
             cur=trial;
             if(cur.energy<best.energy){
                if((int)cur.energy<(int)best.energy)System.out.println("elapsed "+(System.nanoTime()-t)*1e-9+" evals "+step+" score "+cur.energy);
                best=cur;best.save(root+"sol"+(int)best.energy+".txt");
             }
          }
       }
    }
 }
}
